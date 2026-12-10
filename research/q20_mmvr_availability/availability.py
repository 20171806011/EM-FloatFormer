"""Public MMVR V1 P1 availability-only audit; no held label or RF payload is read."""
import ast, hashlib, io, json, re, struct, urllib.parse, urllib.request, zlib, zipfile

URL="https://zenodo.org/records/12611978/files/P1.zip?download=1"
LENGTH=24_808_906_821
LIMIT=600_000
WANTED=("README.md","data_split.npz","d1s1/029/00133_meta.npz")
WANT_PREFIX="d1s1/029/"
transfer=0
def R(start,end):
    global transfer
    assert 0<=start<=end<LENGTH
    size=end-start+1
    assert transfer+size<=LIMIT
    q=urllib.request.Request(URL+"&mmvr_m6_metadata="+str(start),headers={
         "Range":f"bytes={start}-{end}", "Accept-Encoding":"identity"})
    with urllib.request.urlopen(q,timeout=40) as f:
        assert f.status==206 and f.headers["Content-Range"]==f"bytes {start}-{end}/{LENGTH}"
        data=f.read(size+1)
    assert len(data)==size
    transfer+=len(data)
    return data

def storage():
    tail=R(LENGTH-65536,LENGTH-1)
    z=tail.rfind(b"PK\x06\x06")
    if z<0:raise ValueError("ZIP64 EOCD not found")
    magic,_,v,c,d,d0,n1,n2,sz,start=struct.unpack_from("<4sQ2H2I4Q",tail,z)
    assert d==d0==0 and n1==n2 and start+sz<LENGTH
    central=R(start,start+262143)
    pos=0;alln=[]
    wanted={}
    while central[pos:pos+4]==b"PK\x01\x02":
        at=pos
        rec=struct.unpack_from("<4s6H3I5H2I",central,pos)
        _,_,_,flags,method,_,_,crc,comp,uncomp,fn,extra,comment,_,_,_,off=rec
        pos+=46+fn+extra+comment
        if pos>len(central):break
        name=central[at+46:at+46+fn].decode()
        alln.append(name)
        if name in WANTED:
            assert off<2**32-1 and comp<2**32-1 and uncomp<2**32-1
            assert flags&1==0 and method in [0,8]
            wanted[name]=(off,comp,uncomp,method,crc)
    assert tuple(sorted(wanted))==tuple(sorted(WANTED))
    info=dict(zip_entries=n1, central_directory_size=sz, provider_archive_bytes=LENGTH,
        dev_member_counts_in_capped_partial_directory={
           k:sum(a.startswith(WANT_PREFIX) and a.endswith("_"+k+".npz") for a in alln)
           for k in ("meta","radar","bbox","pose","mask")})
    blobs={}
    for name,(offset,comp,uncomp,method,crc) in wanted.items():
        assert comp<50_000 and uncomp<600_000,(name,comp,uncomp)
        h=R(offset,offset+29)
        assert h[:4]==b"PK\x03\x04"
        nf,ne=struct.unpack_from("<2H",h,26)
        raw=R(offset+30,offset+30+nf+ne+comp-1)
        assert raw[:nf].decode()==name
        body=raw[nf+ne:]
        body=zlib.decompress(body,-15) if method==8 else body
        assert len(body)==uncomp and zlib.crc32(body)==crc
        blobs[name]=body
    return info,blobs

def fields(data):
    results={}
    with zipfile.ZipFile(io.BytesIO(data)) as f:
        for name in f.namelist():
            with f.open(name) as fp:
                assert fp.read(6)==b"\x93NUMPY"
                v=tuple(fp.read(2))
                assert v in [(1,0),(2,0),(3,0)]
                length=int.from_bytes(fp.read(2 if v==(1,0) else 4),"little")
                assert 0<length<=8192
                hh=ast.literal_eval(fp.read(length).decode("utf-8" if v==(3,0) else "latin1"))
                assert set(hh)=={"descr","shape","fortran_order"}
                results[name]={"dtype":hh["descr"],"shape":list(hh["shape"]),"fortran":hh["fortran_order"]}
    return results

def main():
    info,blobs=storage()
    info["metadata_bytes_fetched"]=transfer
    info["members"]={name:{"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
        for name,b in blobs.items()}
    info["development_npz_header_only"]=fields(blobs["d1s1/029/00133_meta.npz"])
    info["split_npz_header_only"]=fields(blobs["data_split.npz"])
    docs=blobs["README.md"].decode()
    # This availability receipt prints only whether source vocabulary occurs.
    info["readme_sync_words"]={a:len(re.findall(a,docs,re.I)) for a in
           ("timestamp","residual","validity","dropped","confidence","meta","sync")}
    print(json.dumps(info,indent=2,sort_keys=True))
    return info,blobs

if __name__=="__main__": main()

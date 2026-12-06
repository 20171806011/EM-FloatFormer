"""Inspect just the first 275002 and last 65536 bytes of the pinned ZIP64."""
import io
import json
import re
import struct
import sys
import zipfile
import zlib
import pyarrow.parquet as pq

SIZE = 9989256298

def read_range(data, headers, start, stop):
    with open(data, 'rb') as f:
        b = f.read()
    with open(headers) as f:
        hdr = f.read()
    assert re.search(r'^HTTP/\S+ 206\b', hdr, re.M)
    assert re.search(fr'^content-range: bytes {start}-{stop}/{SIZE}$',hdr,re.M|re.I)
    assert len(b)==stop-start+1
    return b

def main(front, front_headers, back, back_headers):
    a = read_range(front, front_headers, 0, 275001)
    b = read_range(back, back_headers, SIZE-65536, SIZE-1)
    p = b.rfind(b'PK\x06\x06')
    assert p>=0
    num, length, offset = struct.unpack_from('<QQQ',b,p+32)
    assert num==3 and offset-(SIZE-65536)+length==p
    # Parse the central directory without synthesizing a 10 GB sparse file.
    p = offset-(SIZE-65536)
    members = []
    for _ in range(num):
        assert b[p:p+4]==b'PK\x01\x02'
        crc, compressed, plain=struct.unpack_from('<III', b,p+16)
        n,e,c=struct.unpack_from('<HHH',b,p+28)
        o,=struct.unpack_from('<I',b,p+42)
        name=b[p+46:p+46+n].decode('ascii')
        extra=b[p+46+n:p+46+n+e]
        while extra:
            kind, elen=struct.unpack_from('<HH',extra)
            if kind==1:
                assert plain==compressed==0xffffffff and elen==16
                plain,compressed=struct.unpack_from('<QQ',extra,4)
            extra=extra[4+elen:]
        members.append(dict(name=name, plain=plain, compressed=compressed, offset=o, crc32=crc))
        p+=46+n+e+c
    meta=members[1]
    assert meta['name']=='single_scs_ch11/meta.parquet'
    o=meta['offset']
    assert a[o:o+4]==b'PK\x03\x04'
    assert struct.unpack_from('<H',a,o+8)[0]==zipfile.ZIP_DEFLATED
    n,e=struct.unpack_from('<HH',a,o+26)
    assert a[o+30:o+30+n].decode()==meta['name']
    start=o+30+n+e
    raw=zlib.decompress(a[start:start+meta['compressed']],-15)
    assert len(raw)==meta['plain'] and zlib.crc32(raw)==meta['crc32']
    tab=pq.ParquetFile(io.BytesIO(raw)).read()
    cols=['receiver_name','channel','bandwidth','rep_nr','collection_start']
    vals={c:sorted(set(tab[c].to_pylist())) for c in cols}
    print(json.dumps(dict(members=members,range_bytes=len(a)+len(b),metadata_rows=tab.num_rows,
                          collection_start_min=str(vals.pop('collection_start')[0]),
                          collection_start_max=str(max(tab['collection_start'].to_pylist())),
                          unique=vals),sort_keys=True,indent=2))
if __name__=='__main__':
    main(*sys.argv[1:])

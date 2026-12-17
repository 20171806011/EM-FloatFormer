import concurrent.futures as fut, hashlib, json, pathlib, struct, subprocess, tempfile, time
D=pathlib.Path(__file__).resolve().parent
URL='https://darus.uni-stuttgart.de/api/access/datafile/:persistentId?persistentId=doi:10.18419/darus-3150/2'
TOTAL,N,STRIDE,W,NW=5419800120,27510,197012,16,12
def obtain(j):
    first=(2*j+1)*N//(2*NW)
    lo,hi=first*STRIDE,(first+W)*STRIDE-1
    path=D/'raw'/f'w{j:02}.bin'
    def verify(b):
        return len(b)==hi-lo+1 and all(struct.unpack_from('<Q',b,k*STRIDE)[0]+16==STRIDE for k in range(W))
    if not path.exists() or not verify(path.read_bytes()):
        with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
            h,body=pathlib.Path(tmp)/'headers',pathlib.Path(tmp)/'body'
            for attempt in range(4):
                cmd=['curl','-fLsS','--connect-timeout','20','--max-time','110','--max-filesize',str(hi-lo+1),'--range',f'{lo}-{hi}','-D',str(h),'-o',str(body),URL+'&window='+str(j)+'&trial='+str(attempt)]
                p=subprocess.run(cmd,capture_output=True)
                if p.returncode==0 and f'content-range: bytes {lo}-{hi}/{TOTAL}' in h.read_text().lower() and verify(body.read_bytes()):
                    body.replace(path)
                    break
                time.sleep(1+attempt)
            else: raise RuntimeError('wrong HTTP range or body, window '+str(j)+': '+p.stderr.decode())
    return {'window':j,'first_record':first,'first_byte':lo,'last_byte':hi,'bytes':path.stat().st_size,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
if __name__=='__main__':
    (D/'raw').mkdir(exist_ok=True)
    with fut.ThreadPoolExecutor(3) as e:
        rows=list(e.map(obtain,range(NW)))
    manifest=D/'ranges.json'
    if manifest.exists():
        if json.loads(manifest.read_text())!=rows: raise ValueError('public data differ from checked-in manifest')
    else:
        manifest.write_text(json.dumps(rows,indent=2)+'\n')

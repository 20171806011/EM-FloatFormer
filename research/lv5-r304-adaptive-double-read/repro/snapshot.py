"""Create a local, inspectable R304 recovery snapshot, omitting binary files."""
import pathlib,hashlib,zipfile,datetime,sys
base=pathlib.Path(__file__).resolve().parent
files=[]
for name in ['audit','search','inequality','original']:
    files.extend(p for p in sorted((base/name).glob('*')) if p.suffix in ('.py','.cpp','.hpp','.h','.md','.json','.jsonl','.log','.txt','.out','.csv','.tbl','.tsv','.dat'))
files += [p for p in base.glob('*') if p.suffix in ('.py','.md','.txt','.json','.sh')]
path=base/'checkpoints'/((sys.argv[1] if len(sys.argv)>1 else datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%d_%H%M'))+'_UTC.zip')
with zipfile.ZipFile(path,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for p in sorted(set(files)):z.write(p,p.relative_to(base))
with zipfile.ZipFile(path) as z:
    assert z.testzip() is None
    print(path,len(z.namelist()),path.stat().st_size,hashlib.sha256(path.read_bytes()).hexdigest())


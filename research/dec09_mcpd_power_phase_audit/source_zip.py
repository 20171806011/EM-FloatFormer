from urllib.request import Request,urlopen
import hashlib,pathlib,sys,zipfile,re
url='https://zenodo.org/records/18153931/files/dataset_MCPD_TWCFR.zip?download=1'
limit=8_000_000
md5='798ab0dac6d454c4a949013e01a3ffb6'
dst=pathlib.Path("raw/dataset_MCPD_TWCFR.zip")
if '--download' in sys.argv:
    req=Request(url,headers={"User-Agent":"EM-FloatFormer bounded public research source audit","Accept-Encoding":"identity"})
    with urlopen(req,timeout=45) as res:
        assert res.status==200,res.status
        payload=res.read(limit+1)
    assert len(payload)<=limit and hashlib.md5(payload).hexdigest()==md5
    dst.parent.mkdir(exist_ok=True)
    dst.write_bytes(payload)
payload=dst.read_bytes()
assert len(payload)<=limit and hashlib.md5(payload).hexdigest()==md5
print(len(payload),hashlib.sha256(payload).hexdigest())
with zipfile.ZipFile(dst) as zf:
    for f in zf.infolist():
        print(f.filename,f.file_size,f.compress_size,hex(f.CRC))

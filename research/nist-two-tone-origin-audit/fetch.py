#!/usr/bin/env python3
"""Extract JUST these public members, then verify their uncompressed hashes.
Use --zip to read a local NIST imd3 sdr0.zip, otherwise read official HTTPS ranges.
"""
import argparse, hashlib, io, json, os, struct, urllib.request, zipfile, zlib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
P=argparse.ArgumentParser();P.add_argument('--data',type=Path,required=True);P.add_argument('--zip',type=Path);a=P.parse_args()
here=Path(__file__).resolve().parent
r=json.loads((here/'results.json').read_text());s=json.loads((here/'calibrated.json').read_text())
files=dict(r['calibration_files_sha256'])
for d in list(r['captures'].values())+list(s['files'].values()):files[d['member']]=d['sha256']
base='https://nist-oar-cache.s3.amazonaws.com/prd/gen0/mds2-2628/imd3%20sdr0.zip'
size=772741579; etag='"0985c87693ff43cc50286176f942a80f-15"'
def seg(lo,hi):
 if not 0<=lo<hi<=size:raise ValueError((lo,hi))
 req=urllib.request.Request(base,headers={'Range':f'bytes={lo}-{hi-1}','If-Match':etag})
 with urllib.request.urlopen(req,timeout=120) as res:
  if res.status!=206 or res.headers['Content-Range']!=f'bytes {lo}-{hi-1}/{size}':raise RuntimeError('Unexpected Range response')
  data=res.read(hi-lo+1)
 if len(data)!=hi-lo:raise RuntimeError('Range length changed')
 return data
class Tail(io.RawIOBase):
 """ZIP central directory from final 1 MiB. Only supports catalog access."""
 def __init__(self):
  self.pos=0;self.tail=seg(size-2**20,size)
 def tell(self):return self.pos
 def seek(self,off,whence=0):self.pos=[0,self.pos,size][whence]+off;return self.pos
 def read(self,n=-1):
  lo=self.pos; hi=min(size,self.pos+n) if n>=0 else size
  if lo<size-len(self.tail):raise ValueError('central directory outside pinned tail')
  self.pos=hi;return self.tail[lo+len(self.tail)-size:hi+len(self.tail)-size]
with zipfile.ZipFile(a.zip if a.zip else Tail()) as z:info={n:z.getinfo(n) for n in files}
def one(name):
 if a.zip:
  with zipfile.ZipFile(a.zip) as z:data=z.read(name)
 else:
  e=info[name];lo=e.header_offset;buff=seg(lo,min(size,lo+e.compress_size+4096))
  if buff[:4]!=b'PK\x03\x04' or e.compress_type!=zipfile.ZIP_DEFLATED:raise ValueError(name)
  nlen,elen=struct.unpack_from('<HH',buff,26);start=30+nlen+elen
  if buff[30:30+nlen].decode()!=name or start+e.compress_size>len(buff):raise ValueError(name)
  data=zlib.decompress(buff[start:start+e.compress_size],-15)
  if len(data)!=e.file_size or zlib.crc32(data)!=e.CRC:raise ValueError(name)
 if hashlib.sha256(data).hexdigest()!=files[name]:raise ValueError('Member content changed: '+name)
 dest=a.data/name;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(data);return name
with ThreadPoolExecutor(3) as pool:
 for name in pool.map(one,sorted(files)):print('verified',name)

from concurrent.futures import ThreadPoolExecutor
from urllib.request import Request,urlopen,HTTPError
from urllib.parse import urlsplit
import hashlib, json, re
from pathlib import Path
ROOT='https://refodat.de/api/v2/objects/refodat_mods_00000072/derivates/refodat_derivate_00000004/contents/'
SPEC={'dir':('',None,262144),'cfr_header':('rhino/Tx_0_to_Rx_0-350/Data/FrequencyResponses.h5',(0,511),512),
      'tx':('rhino/Tx_0_to_Rx_0-350/Data/LocationTx.h5',None,2097152),
      'rx':('rhino/Tx_0_to_Rx_0-350/Data/LocationRx.h5',None,2097152),
      'sphere1':('rhino/Sphere_1/Data/Location.h5',None,2097152),
      'sphere2':('rhino/Sphere_2/Data/Location.h5',None,2097152)}
def one(item):
 k,(key,span,cap)=item
 u=ROOT+key
 hdr={'User-Agent':'EM-FloatFormer public research metadata audit','Accept-Encoding':'identity'}
 if span: hdr['Range']=f'bytes={span[0]}-{span[1]}'
 try:
    with urlopen(Request(u,headers=hdr),timeout=25) as f:
      mt=f.headers.get_content_type(); status=f.status; cr=f.headers.get('Content-Range','')
      out={'status':status,'media':mt,'source':u,'security_interstitial':'/pow-challenge' in urlsplit(f.geturl()).path}
      if out['security_interstitial']: return k,out
      if span:
        if f.status!=206 or not re.fullmatch(r'bytes 0-511/[0-9]+',cr): return k,dict(out,range_honored=False)
        out['content_range']=cr
      b=f.read(cap+1)
      assert len(b)<=cap
      out.update(bytes=len(b),body_sha256=hashlib.sha256(b).hexdigest())
      if (k=='dir' and mt in ('application/xml','text/xml','application/json')) or b[:8]==b'\x89HDF\r\n\x1a\n':
        out['storage']='directory_listing' if k=='dir' else 'hdf5'
        Path('private',k+('.xml' if k=='dir' else '.h5')).write_bytes(b)
      return k,out
 except Exception as e:
    return k,{'source':u,'status':getattr(e,'code',None),'error_kind':type(e).__name__}
with ThreadPoolExecutor(max_workers=4) as pool:
 print(json.dumps(dict(pool.map(one,SPEC.items())),indent=2,sort_keys=True))

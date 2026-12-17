from concurrent.futures import ThreadPoolExecutor
from urllib.request import Request,urlopen,HTTPError
from urllib.parse import urlsplit
import hashlib,json
SOURCES={
 'publisher_docs':'https://ems-tu-ilmenau.github.io/dataset/rhino/',
 'repository_landing':'https://refodat.de/receive/refodat_mods_00000072',
 'repository_public_object_meta':'https://refodat.de/api/v2/objects/refodat_mods_00000072',
 'doi_metadata':'https://api.datacite.org/dois/10.71758/refodat.72',
}
def inspect(item):
 k,u=item
 try:
  q=Request(u,headers={'User-Agent':'EM-FloatFormer public research metadata audit','Accept-Encoding':'identity'})
  with urlopen(q,timeout=20) as f:
   b=f.read(4_194_305); assert len(b)<=4_194_304
   maint={'status':f.status,'size':len(b),'media':f.headers.get_content_type(),
          'body_sha256':hashlib.sha256(b).hexdigest(),
          'security_interstitial':'/pow-challenge' in urlsplit(f.geturl()).path,
          'source':u}
   if k in ('publisher_docs','repository_public_object_meta','doi_metadata') and not maint['security_interstitial']:
    from pathlib import Path
    Path('source',k+'.txt').write_bytes(b)
   return k,maint
 except Exception as e:
  return k,{'source':u,'error_kind':type(e).__name__,'status':getattr(e,'code',None)}
with ThreadPoolExecutor(max_workers=4) as ex:
 print(json.dumps(dict(ex.map(inspect,SOURCES.items())),indent=2,sort_keys=True))

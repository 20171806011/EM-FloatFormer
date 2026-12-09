#!/usr/bin/env python3
"""Resume only failed already locked exact public ranges; no sample changes."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import re
import struct
import subprocess
import tempfile
from range_fetch import BASE, S, declared

def retry(a):
    root=Path("raw")
    nm=a["run"]+"_"+str(a["group"])+".bin"
    need=a["last_byte"]-a["first_byte"]+1
    k=f"{a['first_byte']}-{a['last_byte']}"
    with tempfile.TemporaryDirectory() as t:
        h,b=Path(t)/"hdr",Path(t)/"body"
        u=f"{BASE}{a['persistent_id']}&recorded_excerpt_20261209={a['group']}&audit_resume=1"
        cmd=["curl","-fLsS","--connect-timeout","15","--max-time","80","--max-filesize",str(need),
             "--range",k,"-D",str(h),"-o",str(b),u]
        p=subprocess.run(cmd,capture_output=True)
        hdr=h.read_text().lower().splitlines() if h.exists() else []
        status=[v for v in hdr if re.fullmatch(r"http/(?:1\.[01]|2|3) \d{3}(?:\s+[\w ]*)?",v)]
        if p.returncode:
            return a|{"ok":False,"http_status_lines":status,"curl_rc":p.returncode}
        data=b.read_bytes()
        er=f"bytes {k}/{a['published_points']*S}"
        if len(data)==need and f"content-range: {er}" in hdr and f'etag: "{a["expected_etag"]}"' in hdr and all(struct.unpack_from("<Q",data,i*S)[0]+16==S for i in range(4)):
            (root/nm).write_bytes(data)
            return a|{"ok":True,"sha256":sha256(data).hexdigest(),"bytes_read":len(data),"content_range":er}
        return a|{"ok":False,"http_status_lines":status,"bytes_read":len(data),
                  "http_range_valid":f"content-range: {er}" in hdr,
                  "http_etag_valid":f'etag: "{a["expected_etag"]}"' in hdr}
if __name__=="__main__":
    p=Path("byte_manifest.json")
    before=json.loads(p.read_text()); fixed=declared()
    assert len(before)==len(fixed) and all(all(r[k]==v for k,v in l.items()) for r,l in zip(before,fixed,strict=True))
    n0=sum(r["ok"] for r in before)
    targets=[(i,a) for i,a in enumerate(fixed) if not before[i]["ok"]]
    with ThreadPoolExecutor(max_workers=3) as x:
        for (i,_),r in zip(targets,x.map(lambda x:retry(x[1]),targets),strict=True):
            before[i]=r
            p.write_text(json.dumps(before,indent=2,sort_keys=True)+"\n")
            print(r["run"],r["group"],r["ok"],flush=True)
    print(json.dumps({"before":n0,"after":sum(r["ok"] for r in before),"planned":len(before)}))

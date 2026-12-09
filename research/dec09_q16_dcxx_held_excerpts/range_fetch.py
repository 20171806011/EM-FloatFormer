#!/usr/bin/env python3
"""Retrieve only preregistered complete public TFRecord byte ranges."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import re
import struct
import subprocess
import sys
import tempfile

BASE="https://darus.uni-stuttgart.de/api/access/datafile/:persistentId?persistentId=doi:10.18419/DARUS-3831/"
S=525022
RUNS={"dc31":("12",3857,"8e587c04d9efa14fec1675c556815ae5-387"),
      "dc32":("13",4495,"1cb2a8bfcc8c62459b5d34692b858631-451"),
      "dc41":("17",3282,"8efb07aa0be6957f6bb9fd74a1b8b256-329"),
      "dc42":("18",3308,"f71aac71078fe6cc143ba97731fa3d0f-332")}


def declared():
    out=[]
    for r,(pid,n,e) in RUNS.items():
        for j in range(8):
            k=(2*j+1)*n//16
            x=k*S
            y=(k+4)*S-1
            out.append(dict(run=r,group=j,first_record=k,frames=4,first_byte=x,last_byte=y,
                            published_points=n,persistent_id=pid,expected_etag=e))
    return out


def one(a):
    root=Path("raw")
    location=root/(a["run"]+"_"+str(a["group"])+".bin")
    needed=a["last_byte"]-a["first_byte"]+1
    ranged=f"{a['first_byte']}-{a['last_byte']}"
    with tempfile.TemporaryDirectory() as t:
        h,b=Path(t)/"h",Path(t)/"b"
        u=f"{BASE}{a['persistent_id']}&recorded_excerpt_20261209={a['group']}"
        cmd=["curl","-fLsS","--connect-timeout","12","--max-time","55","--max-filesize",str(needed),
             "--range",ranged,"-D",str(h),"-o",str(b),u]
        p=subprocess.run(cmd,capture_output=True)
        headers=h.read_text().lower() if h.exists() else ""
        if p.returncode!=0:
            return a|{"ok":False,"http_status_lines":[line for line in headers.splitlines() if re.fullmatch(r"http/(?:1\.[01]|2|3) \d{3}(?:\s+[\w ]*)?",line)],"curl_rc":p.returncode}
        body=b.read_bytes()
        expected=f"content-range: bytes {ranged}/{a['published_points']*S}"
        expected_etag=f'etag: "{a["expected_etag"]}"'
        valid=(len(body)==needed and expected in headers and expected_etag in headers and
               all(struct.unpack_from("<Q",body,k*S)[0]+16==S for k in range(4)))
        if not valid:
            return a|{"ok":False,"http_range_valid":expected in headers,"http_etag_valid":expected_etag in headers,
                      "bytes_read":len(body)}
        location.write_bytes(body)
        return a|{"ok":True,"sha256":sha256(body).hexdigest(),"bytes_read":len(body),
                  "content_range":expected[len("content-range: "):]}


if __name__=="__main__":
    rows=declared()
    if "--plan" in sys.argv:
        print(json.dumps(rows,indent=2,sort_keys=True))
    else:
        Path("raw").mkdir(exist_ok=True)
        with ThreadPoolExecutor(max_workers=6) as p:
            done=list(p.map(one,rows))
        Path("byte_manifest.json").write_text(json.dumps(done,indent=2,sort_keys=True)+"\n")
        print(json.dumps({"success_count":sum(r["ok"] for r in done),"expected_count":len(done),
                          "failed":[r for r in done if not r["ok"]]},indent=2))

"""Bounded public HTTPS reads, no tokens/accounts; per-tensor authenticity elsewhere."""
from hashlib import sha256
import os
from pathlib import Path
import re
import signal
import subprocess
from tempfile import TemporaryFile
import time
from urllib.parse import urljoin,urlsplit
from plan import BUDGET_WALL_SECONDS, CHUNK, MODEL, REV, need

BASE = f"https://huggingface.co/{MODEL}/resolve/{REV}/"
ALLOWED_HOSTS = frozenset(("huggingface.co","us.aws.cdn.hf.co"))
STDOUT=1


class RangeError(RuntimeError):
    def __init__(self,label,code=None,http=None,received=None):
        super().__init__(label)
        self.code,self.http,self.received=code,http,received


class Reader:
    def __init__(self,work,budget):
        self.work,self.budget,self.reserved,self.received=work,budget,0,0
        self.records=[]
        self.start=time.monotonic()
        self.wire_cap=budget+3*8192*129

    def _file(self,name,download,lo,hi,size,data):
        n = hi-lo
        need(name in ("config.json",
                      "model.safetensors-00001-of-00002.safetensors",
                      "model.safetensors-00002-of-00002.safetensors")
             and 0<n<=CHUNK and 0<=self.reserved<=self.budget-n, "request budget/URL")
        status = 302
        audit = dict(file=name,start=lo,end=hi,expected_bytes=n,http=None,attempts=0,
                     received_bytes=0,elapsed=None,body_verified_to_transport=False)
        url=BASE+name+("?download=true" if download else "")
        t0=time.monotonic()
        self.records.append(audit)
        self.reserved+=n
        for attempt in range(4):
            u=urlsplit(url)
            need(u.scheme=="https" and u.hostname in ALLOWED_HOSTS and u.port in (None,443)
                 and not u.username and not u.password,"redirect outside pinned public source")
            remain=BUDGET_WALL_SECONDS-(time.monotonic()-self.start)
            need(remain>=1,"run elapsed budget")
            command = ["curl","-q","--silent","--proto","=https","--connect-timeout","25",
                       "--max-time",str(min(95,int(remain))),"--max-filesize",str(n if attempt else max(n,8192)),
                       "--header","Accept-Encoding: identity"]
            if download:
                command += ["--range",f"{lo}-{hi-1}"]
            need(self.received <= self.wire_cap-max(8192,n),"HTTP body reserve")
            before = data.tell()
            with TemporaryFile(dir=self.work) as headers:
                need(not any(c in url for c in "\r\n\"\\") and len(url)<=32768,"bad redirect length/character")
                command += ["--dump-header",f"/proc/self/fd/{headers.fileno()}","--config","-"]
                # No -L: validate the redirect TLS and public host first. Never save or
                # expose a signed URL through stdout, receipt, or process arguments.
                code = subprocess.run(command,input=('url = "'+url+'"\n').encode(),stdout=data,
                                      stderr=subprocess.DEVNULL,pass_fds=(headers.fileno(),),check=False).returncode
                headers.seek(0)
                lines = headers.read(65536).decode("ascii",errors="replace").splitlines()
            received = data.tell()-before
            blocks = [j for j,x in enumerate(lines) if x.startswith("HTTP/")]
            response = lines[blocks[-1]:] if blocks else []
            status = int(response[0].split()[1]) if response else None
            hdrs={}
            for line in response[1:]:
                if ":" in line:
                    k,v=line.split(":",1)
                    k=k.lower()
                    need(k not in hdrs or k not in ("location","content-range","content-length","content-encoding"),
                         "duplicate critical HTTP header")
                    hdrs[k]=v.strip()
            self.received += received
            audit.update(http=status,attempts=attempt+1,received_bytes=audit["received_bytes"]+received,
                         elapsed=time.monotonic()-t0,curl_exit=code)
            if status in (301,302,303,307,308) and received<=8192 and "location" in hdrs:
                # A small upstream redirect page, never included in authenticated tensor bytes.
                data.seek(before); data.truncate()
                url=urljoin(url,hdrs["location"])
                continue
            if code or received!=n or status!=(206 if download else 200):
                raise RangeError("OFFICIAL_RANGE_INCOMPLETE" if download else "OFFICIAL_CONFIG_INCOMPLETE",
                                 code,status,received)
            need(hdrs.get("content-encoding","identity")=="identity","content encoding")
            if download:
                need(hdrs.get("content-range")==f"bytes {lo}-{hi-1}/{size}","exact Content-Range mismatch")
            audit["body_verified_to_transport"]=True
            return
        raise RangeError("OFFICIAL_REDIRECT_LIMIT",http=status,received=audit["received_bytes"])

    def ranges(self,name,a,b,size,out):
        self._file(name,True,a,b,size,out)

    def config(self,pin):
        with TemporaryFile(dir=self.work) as out:
            self._file("config.json",False,0,pin["bytes"],pin["bytes"],out)
            out.seek(0)
            raw=out.read(pin["bytes"]+1)
        need(len(raw)==pin["bytes"] and sha256(raw).hexdigest()==pin["sha256"],"actual config pin")
        return raw

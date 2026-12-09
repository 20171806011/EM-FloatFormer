#!/usr/bin/env python3
"""Run the time-stamped, hash-sealed fixture with an already-installed CPU host."""
import argparse,datetime,json,os,socket,subprocess,time,urllib.request
from pathlib import Path
from prepare import sha,HERE

def main(model,runtime,out,port):
    lock=json.loads((HERE/"lock.json").read_text())
    for n,h in lock["files"].items(): assert sha(HERE/n)==h,n
    assert sha(model)==lock["model"]["sha256"] and model.stat().st_size==lock["model"]["bytes"]
    for n,h in lock["runtime"].items(): assert sha(runtime/n)==h,n
    rows=[json.loads(l) for l in (HERE/"inputs.jsonl").read_text().splitlines()]
    assert len(rows)==18
    out.mkdir()
    with socket.socket() as check: check.bind(("127.0.0.1",port))
    env=os.environ.copy()
    env["LD_LIBRARY_PATH"]=str(runtime.resolve())
    env["CUDA_VISIBLE_DEVICES"]=""
    env["GGML_VK_VISIBLE_DEVICES"]=""
    argv=[str((runtime/"llama-server").resolve()),"-m",str(model.resolve()),*lock["server_args"],"--port",str(port)]
    endpoint=f"http://127.0.0.1:{port}"
    opener=urllib.request.build_opener(urllib.request.ProxyHandler({}))
    def req(path,data=None):
        p=None if data is None else json.dumps(data).encode()
        r=urllib.request.Request(endpoint+path,data=p,headers={"Content-Type":"application/json"})
        return json.loads(opener.open(r,timeout=90).read())
    with (out/"server.log").open("w") as log:
        server=subprocess.Popen(argv,env=env,stdout=log,stderr=subprocess.STDOUT)
        try:
            for _ in range(160):
                if server.poll() is not None: raise RuntimeError("server exited")
                try:
                    if req("/health").get("status")=="ok": break
                except Exception: pass
                time.sleep(.125)
            else: raise RuntimeError("loopback server not healthy")
            start=datetime.datetime.now(datetime.timezone.utc).isoformat()
            (out/"run-meta.json").write_text(json.dumps(dict(start_utc=start,lock_sha256=sha(HERE/"lock.json"),
                count=len(rows),loopback_only=True),indent=2,sort_keys=True)+"\n")
            with (out/"raw.jsonl").open("x") as f:
                for r in rows:
                    result=req("/v1/chat/completions",dict(lock["api"],messages=r["messages"]))
                    c=result["choices"][0]
                    assert result.get("usage",{}).get("prompt_tokens",0)<900
                    outrow=dict(case_id=r["case_id"],arm=r["arm"],raw_output=c["message"]["content"],
                                finish_reason=c.get("finish_reason"),usage=result.get("usage"))
                    f.write(json.dumps(outrow,sort_keys=True,separators=(",",":"))+"\n");f.flush()
        finally:
            server.terminate()
            try:server.wait(timeout=10)
            except subprocess.TimeoutExpired:server.kill();server.wait()
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--model",type=Path,required=True)
    p.add_argument("--runtime",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--port",type=int,default=18111)
    a=p.parse_args();main(a.model,a.runtime,a.out,a.port)

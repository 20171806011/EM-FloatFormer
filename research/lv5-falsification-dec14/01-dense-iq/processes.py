"""Pipe harness (custodian). Separate cold reader, main and bank processes."""
import hashlib, os, resource, select, signal, subprocess, sys, time
from collections import Counter
from pathlib import Path
from challenge import need,sha,QUESTIONS,DEN
from grading import Receipt,ARMS,canon,take_json,order

ENV={"OMP_NUM_THREADS":"1","OPENBLAS_NUM_THREADS":"1","MKL_NUM_THREADS":"1",
     "MALLOC_ARENA_MAX":"2","OMP_STACKSIZE":"1M","LC_ALL":"C.UTF-8"}
LOCK=b"LOCKED:7ac36bd43e15d534072647fdd92a0627e30ef36c33062a1930b8329e1a03f4ce\n"
M=593920
R=1310720

class Chain:
    # Caller-owned private digest journal. First commit the exact request;
    # then commit the complete reply BEFORE validating or sending anything else.
    def __init__(self,secret,handle=None):
        self.log=handle
        self.mac=hashlib.sha256(b"custody-v1"+secret).digest()
        self.n=0
    def append(self,label,wire):
        self.mac=hashlib.sha256(self.mac+len(label).to_bytes(2,"big")+label.encode()
                               +len(wire).to_bytes(8,"big")+hashlib.sha256(wire).digest()).digest()
        self.n+=1
        if self.log is not None:
            self.log.write(self.mac.hex()+"\n"); self.log.flush()
            os.fsync(self.log.fileno())

def recv(pipe,n,*,line=False):
    buf=bytearray()
    while len(buf)<n:
        need(select.select([pipe],[],[],15)[0],"READ_TIMEOUT")
        b=os.read(pipe.fileno(),min(n-len(buf),65536))
        need(b,"SHORT_RESPONSE")
        buf.extend(b)
        if line and b'\n' in buf:
            need(buf.index(10)==len(buf)-1,"EXTRA_RESPONSE")
            return bytes(buf)
    need(not line,"OVERLONG_RESPONSE")
    return bytes(buf)

class Worker:
    def __init__(self,lock,stage,totals):
        self.stats=totals.setdefault(stage,Counter())
        self.start=time.monotonic_ns()
        self.closed=False
        role,filename={"old":("reader","content_decoder.py"),"dense":("reader","dense_reader.py"),
                       "main":("main","synthetic_project.py"),
                       "reference":("reference","synthetic_project.py")}[stage]
        base=Path(__file__).resolve().parent
        need(sha((base/"sealed.py").read_bytes())==lock["sealed.py"],"LAUNCHER_CHANGED")
        self.task=subprocess.Popen(
            [sys.executable,"-I","-B",str(base/"sealed.py"),role,str(base/filename),lock[filename]],
            cwd="/",env=ENV,close_fds=True,bufsize=0,stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        self.stats["children"]+=1
        self.inp,self.out,self.err=self.task.stdin,self.task.stdout,self.task.stderr
        try:
            msg=recv(self.err,128,line=True)
            need(msg==LOCK,"POLICY")
        except Exception:
            self.abort()
            raise
        self.stats["locked"]+=1
        self.stats["lock_stderr_B"]+=len(msg)
    def send(self,kind,wire):
        need(type(wire) is bytes,"IMMUTABLE_FRAME")
        need(not select.select([self.out],[],[],0.)[0],"UNSOLICITED_OUTPUT")
        blob=memoryview(wire)
        while blob:
            need(select.select([],[self.inp],[],15)[1],"WRITE_TIMEOUT")
            n=os.write(self.inp.fileno(),blob[:4096])
            need(n>0,"EMPTY_WRITE")
            self.stats[kind+"_input_B"]+=n
            blob=blob[n:]
    def read(self,kind,n,*,line=False):
        a=recv(self.out,n,line=line)
        self.stats[kind+"_output_B"]+=len(a)
        return a
    def reap(self,aborted):
        if self.closed: return
        if aborted:
            try: os.kill(self.task.pid,signal.SIGKILL)
            except ProcessLookupError: pass
        pid,status,r=os.wait4(self.task.pid,0)
        self.closed=True
        self.task.returncode=os.waitstatus_to_exitcode(status)
        self.stats["cpu_user_us"]+=round(1e6*r.ru_utime)
        self.stats["cpu_kernel_us"]+=round(1e6*r.ru_stime)
        self.stats["max_child_peak_rss_KiB"]=max(self.stats["max_child_peak_rss_KiB"],r.ru_maxrss)
        self.stats["child_wall_sum_ns_incl_wait"]+=time.monotonic_ns()-self.start
        self.stats["exit_ok" if self.task.returncode==0 else "nonzero"]+=1
        self.inp.close(); self.err.close(); self.out.close()
        if not aborted: need(self.task.returncode==0,"NONZERO_EXIT")
    def abort(self): self.reap(True)
    def finish(self):
        self.inp.close()
        for h in (self.out,self.err):
            need(select.select([h],[],[],15)[0] and os.read(h.fileno(),1)==b'',"NOT_CLEAN_EOF")
        self.reap(False)

def project(stage,raw,lock,totals):
    w=Worker(lock,stage,totals)
    try:
        w.send("raw",raw); w.inp.close()
        out=w.read("frame",M if stage=="main" else R)
        w.finish()
        return out
    finally:
        if not w.closed: w.abort()

def trial(pages,lock,counters,chain):
    mains,banks,rows={}, {}, []
    repeated={k:[] for k in DEN}
    for index,p in enumerate(pages):
        prefix=str(index)
        chain.append(prefix+":origin",p.raw)
        packet=project("main",p.raw,lock,counters)
        chain.append(prefix+":sealed",packet)
        mh=mains[index]=sha(packet)
        rc=Counter(packet[i*5120:(i+1)*5120] for i in range(64))
        repeated[p.family].append(max(rc.values()))
        # No cache: project each reference cold, only after the corresponding
        # restricted reader is ready. Each bank serves just one response.
        for arm in ARMS:
            for d in (0,1):
                code=f"{prefix}:{arm}:{d}:"
                w=Worker(lock,arm,counters)
                try:
                    need(sha(packet)==mh,"PREFIX_CHANGED")
                    chain.append(code+"replay",packet)
                    w.send("prefix",packet)
                    ready=w.read("ready",64,line=True)
                    need(ready==b"READY\n","NOT_READY")
                    for slot,q in enumerate(order(p,d)):
                        token=code+str(slot)
                        ref=p.refs[q]
                        chain.append(token+"external",ref)
                        b=project("reference",ref,lock,counters)
                        bh=sha(b)
                        need(banks.setdefault((index,q),bh)==bh,"BANK_BYTE_INSTABILITY")
                        chain.append(token+"request",b)
                        stamp=time.monotonic_ns()
                        w.send("bank",b)
                        reply=w.read("reply",4096,line=True)
                        w.stats["query_wall_sum_ns"]+=time.monotonic_ns()-stamp
                        chain.append(token+"answer",reply)
                        take_json(reply,arm)
                        rows.append(Receipt(arm,index,d,slot,mh,bh,reply))
                        w.stats["complete_requests"]+=1
                    w.finish()
                finally:
                    if not w.closed: w.abort()
    return mains,banks,rows,{k:dict(sorted(Counter(v).items())) for k,v in repeated.items()}

def counts_gate(tallies):
    for arm,n in (("old",28),("dense",28),("main",14),("reference",224)):
        c=tallies[arm]
        need(c["children"]==c["locked"]==c["exit_ok"]==n,"CHILDREN_COUNT")
        need(c["lock_stderr_B"]==len(LOCK)*n,"LOCK_B")
        if arm in ARMS:
            need(c["prefix_input_B"]==M*n and c["bank_input_B"]==R*n*4
                 and c["complete_requests"]==4*n and c["ready_output_B"]==6*n,
                 "READER_TRAFFIC")
        else:
            need(c["raw_input_B"]==n*(65536 if arm=="main" else 6152) and
                 c["frame_output_B"]==n*(M if arm=="main" else R),"PROJECT_TRAFFIC")

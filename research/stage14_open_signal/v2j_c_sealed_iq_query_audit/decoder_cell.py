"""Independent defensive Linux child for a small public/std-lib decoder.

The parent sends only public decoder source and its allowed request through a
pipe. After initialization, seccomp permits memory, clock and operations on
the already-open pipe descriptors; no new files, network or child process.
This tests input isolation, not correctness or radio generalization.
"""
import argparse
import ast
import base64
import binascii
import collections
import ctypes
import errno
import hashlib
import io
import itertools
import json
import math
import os
from pathlib import Path
import resource
import selectors
import time
import socket
import statistics
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

SCOPE = "PUBLIC_DECODER_FRESH_PIPE_ONLY"
CAP_SOURCE = 128*1024
PREFIX = 116*2560*2
CAP_REQUEST = 32*1024
CPU_S = 6
AS_BYTES = 512*1024**2
STD_MODULES = {
    "base64","binascii","collections","hashlib","io","itertools","json",
    "math","statistics","struct","sys",
}
PASS = [
    "read","write","readv","writev","close","lseek","fstat","brk","mmap","munmap",
    "mprotect","madvise","mremap","futex","clock_gettime","clock_getres","gettimeofday",
    "getrandom","getpid","gettid","rt_sigaction","rt_sigprocmask","rt_sigreturn",
    "sigaltstack","getrusage","sched_yield","exit","exit_group",
]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_policy(source):
    tree=ast.parse(source,filename="<public decoder>",mode="exec")
    for k in ast.walk(tree):
        if isinstance(k,ast.Import):
            require(all(x.name in STD_MODULES for x in k.names),"unreviewed decoder dependency")
        if isinstance(k,ast.ImportFrom):
            require(not k.level and k.module in STD_MODULES,"unreviewed decoder dependency")
        if isinstance(k,ast.Name):
            require(k.id not in {"eval","exec","compile","__import__","globals","locals","breakpoint"},
                    "dynamic decoder facility excluded")
    return compile(tree,"<public decoder>","exec")


def install():
    require(sys.platform=="linux" and os.uname().machine=="x86_64","tested Linux ABI only")
    lib=ctypes.CDLL("libseccomp.so.2",use_errno=True)
    lib.seccomp_init.argtypes=[ctypes.c_uint32]
    lib.seccomp_init.restype=ctypes.c_void_p
    lib.seccomp_syscall_resolve_name.argtypes=[ctypes.c_char_p]
    lib.seccomp_syscall_resolve_name.restype=ctypes.c_int
    lib.seccomp_rule_add.argtypes=[ctypes.c_void_p,ctypes.c_uint32,ctypes.c_int,ctypes.c_uint]
    lib.seccomp_rule_add.restype=ctypes.c_int
    lib.seccomp_load.argtypes=[ctypes.c_void_p]
    lib.seccomp_load.restype=ctypes.c_int
    lib.seccomp_release.argtypes=[ctypes.c_void_p]
    lib.seccomp_release.restype=None
    ctx=lib.seccomp_init(0x00050000 | errno.EPERM)
    require(bool(ctx),"seccomp context")
    try:
        for name in PASS:
            nr=lib.seccomp_syscall_resolve_name(name.encode())
            require(nr>=0 and lib.seccomp_rule_add(ctx,0x7fff0000,nr,0)==0,
                    "seccomp rule: "+name)
        require(lib.seccomp_load(ctx)==0,"kernel does not permit the isolation filter")
    finally:
        lib.seccomp_release(ctx)


def guard_proof():
    # Call native OS seams directly in the bootstrap, even if the decoder
    # itself never tries them; preserve only labels / EPERM signals.
    tests = {"open":lambda: os.open("/",os.O_RDONLY),
             "socket":lambda: socket.socket(socket.AF_INET,socket.SOCK_STREAM),
             "lookup":lambda: os.stat("/"),
             "spawn":lambda: os.posix_spawn("/bin/true",["true"],{})}
    deny=[]
    for key,call in tests.items():
        try:
            value=call()
        except OSError as ex:
            require(ex.errno in (errno.EACCES,errno.EPERM),"unexpected guard result")
            deny.append(key)
        else:
            if key=="open":
                os.close(value)
            elif key=="socket":
                value.close()
            raise ValueError("independent OS guard did not deny "+key)
    return deny


def take(n):
    v=sys.stdin.buffer.read(n)
    require(len(v)==n,"noncanonical capsule length")
    return v


class TraceIn:
    """Bytes consumed by the decoder, separated at its observed READY line."""
    def __init__(self, native):
        self.native=native
        self.total=0
        self.ready=False
        self.early=hashlib.sha256()
        self.late=hashlib.sha256()
        self.late_count=0
        self.buffer=self

    def tracked(self,data):
        self.total+=len(data)
        require(self.total<=PREFIX+CAP_REQUEST,"unexpected decoder input length")
        if self.ready:
            self.late.update(data)
            self.late_count+=len(data)
        else:
            self.early.update(data)
        return data

    def read(self,n=-1):
        return self.tracked(self.native.read(n))

    def readline(self,n=-1):
        return self.tracked(self.native.readline(n))


class ReadyOut:
    """Do not let READY cross the process boundary before the full prefix."""
    def __init__(self, writer, trace):
        self.writer=writer
        self.trace=trace
        self.pending=b""
        self.output=0
        self.buffer=self

    def write(self,piece):
        n=len(piece)
        if type(piece) is str:
            piece=piece.encode("utf-8")
        require(type(piece) is bytes,"stdout protocol")
        if self.trace.ready:
            self.output+=len(piece)
            require(self.output<=128*1024,"decoder output too large")
            self.writer.write(piece)
        else:
            self.pending+=piece
            require(b"READY\n".startswith(self.pending),"output before READY")
            if self.pending==b"READY\n":
                require(self.trace.total==PREFIX,"READY before consuming full prefix")
                self.trace.ready=True
                self.writer.write(self.pending)
                self.writer.flush()
        return n

    def flush(self):
        self.writer.flush()


def child():
    sl=struct.unpack(">Q",take(8))[0]
    require(0<sl<=CAP_SOURCE,"public source size")
    source=take(sl)
    code=source_policy(source)
    resource.setrlimit(resource.RLIMIT_CPU,(CPU_S,CPU_S))
    resource.setrlimit(resource.RLIMIT_AS,(AS_BYTES,AS_BYTES))
    sys.argv=["<public decoder>"]
    r=TraceIn(sys.stdin.buffer)
    sys.stdin=r
    sys.stdout=ReadyOut(sys.stdout.buffer,r)
    attempts=[]
    install()
    denied=guard_proof()
    blocked_prefixes=("open","socket.","subprocess.","os.listdir","os.scandir","os.system",
                      "os.exec","os.spawn","os.posix_spawn","ctypes.dlopen")
    def observer(event,args):
        if event.startswith(blocked_prefixes):
            if len(attempts)<8:
                attempts.append(event)
            raise PermissionError("external decoder input is forbidden")
    sys.addaudithook(observer)
    rc=0
    try:
        exec(code,{"__name__":"__main__","__file__":"<public decoder>"})
    except SystemExit as ex:
        rc=0 if ex.code in (None,0) else 1
    finally:
        detail=dict(scope=SCOPE,host_syscall_guard=True,denied_bootstrap_syscalls=denied,
                    decoder_attempted_external=attempts,decoder_source_sha256=digest(source),
                    prefix_before_READY_bytes=r.total-r.late_count,prefix_before_READY_sha256=r.early.hexdigest(),
                    late_request_bytes=r.late_count,late_request_sha256=r.late.hexdigest(),
                    interpretation_only=True)
        print(json.dumps(detail,sort_keys=True,separators=(",",":")),file=sys.stderr)
    sys.stdout.flush()
    require(r.ready and r.late_count and not attempts,"decoder violated its sealed transcript")
    return rc


def read_exact_file(path,cap):
    # The parent, not the guarded decoder, is allowed to open its
    # three selected local or reproducible manifest-bound inputs.
    with path.open("rb") as f:
        v=f.read(cap+1)
    require(0<len(v)<=cap,"invalid input item size")
    return v


def ready_line(fd,deadline):
    with selectors.DefaultSelector() as sel:
        sel.register(fd,selectors.EVENT_READ)
        answer=b""
        while answer!=b"READY\n":
            delay=deadline-time.monotonic()
            require(delay>0 and sel.select(delay),"missing READY")
            v=os.read(fd.fileno(),16)
            require(bool(v),"decoder exited before READY")
            answer+=v
            require(b"READY\n".startswith(answer),"output not only READY before late input")


def write_before(fd,data,deadline):
    with selectors.DefaultSelector() as sel:
        sel.register(fd,selectors.EVENT_WRITE)
        remaining=memoryview(data)
        while remaining:
            delay=deadline-time.monotonic()
            require(delay>0 and sel.select(delay),"decoder pipe timed out")
            try:
                n=os.write(fd.fileno(),remaining[:32768])
            except BlockingIOError:
                continue
            require(n>0,"closed decoder stdin")
            remaining=remaining[n:]


def launch(decoder,prefix,request):
    src=read_exact_file(decoder,CAP_SOURCE)
    pkt=read_exact_file(prefix,PREFIX)
    require(len(pkt)==PREFIX,"not a full116 BF16 page")
    source_policy(src)
    with TemporaryDirectory(prefix="isolated-public-readout-") as d:
        env=dict(HOME=d,TMPDIR=d,PATH="/nonexistent",LANG="C.UTF-8")
        run=subprocess.Popen([sys.executable,"-I","-B","-S",str(Path(__file__).resolve()),"--cell"],
                             stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                             cwd=d,env=env,close_fds=True,start_new_session=True,bufsize=0)
        try:
            deadline=time.monotonic()+20
            os.set_blocking(run.stdin.fileno(),False)
            write_before(run.stdin,struct.pack(">Q",len(src))+src+pkt,deadline)
            ready_line(run.stdout,deadline)
            # Intentionally open the late-input file only after the child has
            # independently acknowledged reading the exact fixed-length prefix.
            late=read_exact_file(request,CAP_REQUEST)
            write_before(run.stdin,late,deadline)
            run.stdin.close()
            run.stdin=None
            out,err=run.communicate(timeout=max(1,deadline-time.monotonic()))
        except BaseException:
            run.kill()
            run.communicate()
            raise
    if run.returncode:
        raise ValueError("isolated decoder stopped with exit "+str(run.returncode))
    info=json.loads(err)
    require(out and info["scope"]==SCOPE and info["host_syscall_guard"] is True
            and info["denied_bootstrap_syscalls"]==["open","socket","lookup","spawn"]
            and info["decoder_attempted_external"]==[]
            and info["prefix_before_READY_sha256"]==digest(pkt)
            and info["prefix_before_READY_bytes"]==PREFIX
            and info["late_request_bytes"]==len(late) and info["late_request_sha256"]==digest(late)
            and info["decoder_source_sha256"]==digest(src),"isolated runner receipt")
    return out,info


def main():
    if sys.argv[1:]==["--cell"]:
        return child()
    parser=argparse.ArgumentParser(allow_abbrev=False,description=__doc__)
    parser.add_argument("--decoder",type=Path,required=True)
    parser.add_argument("--prefix",type=Path,required=True)
    parser.add_argument("--request",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    opts=parser.parse_args()
    opts.out.mkdir(mode=0o700,exist_ok=False)
    out,proof=launch(opts.decoder,opts.prefix,opts.request)
    (opts.out/"decoder_stdout").write_bytes(out)
    (opts.out/"isolation.json").write_text(json.dumps(proof,sort_keys=True,indent=2)+"\n")
    print(json.dumps(dict(status="ISOLATED_DECODE_OBSERVED",out_sha256=digest(out),**proof),
                     sort_keys=True))
    return 0


if __name__=="__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Trusted launcher for reviewed, hash-pinned code. Linux x86_64, libseccomp.
No challenge, sample, reference or control response exists in the child at import.
The one-way handshake is sent only after the per-process allowlist and probes.
"""
import ctypes as C, errno, hashlib, importlib.util, json, os, resource, socket
import struct, subprocess, sys
HARD_AS = 2_999_984_128
MAX_CPU = 25

def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def filter_on():
    lib=C.CDLL("libseccomp.so.2",use_errno=True)
    lib.seccomp_init.argtypes=[C.c_uint32]
    lib.seccomp_init.restype=C.c_void_p
    lib.seccomp_rule_add.argtypes=[C.c_void_p,C.c_uint32,C.c_int,C.c_uint]
    lib.seccomp_rule_add.restype=C.c_int
    lib.seccomp_syscall_resolve_name.argtypes=[C.c_char_p]
    lib.seccomp_syscall_resolve_name.restype=C.c_int
    lib.seccomp_load.argtypes=[C.c_void_p]
    lib.seccomp_load.restype=C.c_int
    lib.seccomp_release.argtypes=[C.c_void_p]
    libc=C.CDLL(None,use_errno=True)
    libc.prctl.argtypes=[C.c_int,C.c_ulong,C.c_ulong,C.c_ulong,C.c_ulong]
    need(libc.prctl(38,1,0,0,0)==0,"NO_NEW_PRIVS")
    allow="""read write close fstat lseek brk munmap mmap mremap mprotect
    madvise exit exit_group rt_sigreturn rt_sigprocmask rt_sigaction
    futex restart_syscall sched_yield clock_gettime clock_nanosleep
    getpid gettid getrandom getrusage""".split()
    ctx=lib.seccomp_init(0x00050000 | errno.EPERM)
    need(ctx, "SECCOMP_INIT")
    for action in allow:
        nr=lib.seccomp_syscall_resolve_name(action.encode())
        need(nr>=0 and lib.seccomp_rule_add(ctx,0x7fff0000,nr,0)==0,'RULE')
    need(lib.seccomp_load(ctx)==0, "SECCOMP_LOAD")
    lib.seccomp_release(ctx)
    for action,fn in (
        ("open", lambda: os.open("/dev/null",os.O_RDONLY)),
        ("lookup", lambda: os.stat("/dev/null")),
        ("socket", lambda: socket.socket()),
        ("spawn", lambda: os.posix_spawn("/bin/false",["false"],{}))):
        try:
            fn()
        except OSError as e:
            need(e.errno==errno.EPERM, "DENIAL_"+action)
        else:
            raise RuntimeError("MISSING_DENIAL_"+action)
    return hashlib.sha256(" ".join(allow).encode()).hexdigest()

def main():
    need(len(sys.argv)==4,"ARGC")
    mode, program, expected=sys.argv[1:]
    need(mode in ("reader","reference","main"),"MODE")
    resource.setrlimit(resource.RLIMIT_AS,(HARD_AS,HARD_AS))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_CPU,(MAX_CPU,MAX_CPU))
    need(resource.getrlimit(resource.RLIMIT_AS)==(HARD_AS,HARD_AS),"LIMIT")
    sys.argv=["program.py",mode]
    source=open(program,"rb").read()
    need(hashlib.sha256(source).hexdigest()==expected,"HASH")
    module=type(sys)("frozen")
    module.__file__="program.py"
    sys.modules["frozen"]=module
    exec(compile(source, module.__file__, 'exec'),module.__dict__)
    if hasattr(module,"warmup"):
        module.warmup()
    need(len(os.listdir("/proc/self/task"))==1,"THREAD_BOUNDARY")
    need(set(os.listdir("/proc/self/fd"))<=set("0123"),"FD_BOUNDARY")
    try:
        os.fstat(3)
    except OSError as e:
        need(e.errno==errno.EBADF,'FD3')
    else:
        raise RuntimeError("EXTRA_FD")
    policy=filter_on()
    print("LOCKED:"+policy,file=sys.stderr,flush=True)
    if mode=="reader":
        return module.main()
    n,m=(65536,593920) if mode=="main" else (6152,1310720)
    raw=sys.stdin.buffer.read(n+1)
    need(len(raw)==n,"FRAME")
    out=getattr(module,"project_"+mode)(raw)
    need(type(out) is bytes and len(out)==m,"PACKET")
    sys.stdout.buffer.write(out)
    sys.stdout.buffer.flush()
    return 0
if __name__=="__main__":
    raise SystemExit(main())


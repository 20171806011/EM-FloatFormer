"""Native x86-64 Linux confinement only. No Torch, no repository code."""
from __future__ import annotations
import ctypes as C
from ctypes import c_void_p as P, c_uint as U, c_int as I, c_uint64 as D
import errno
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import sys
import time

LIMIT = 2_999_984_128
ENV = dict(OMP_NUM_THREADS="4", MKL_NUM_THREADS="4", OPENBLAS_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1", PYTEST_DISABLE_PLUGIN_AUTOLOAD="1",
           MALLOC_ARENA_MAX="2", OMP_STACKSIZE="1M", TORCH_FORCE_WEIGHTS_ONLY_LOAD="1",
           CUDA_VISIBLE_DEVICES="")
BASE_ENV = dict(**ENV,PATH="/usr/bin:/bin",LANG="C.UTF-8")
# Native glibc NPTL: VM, FS, FILES, SIGHAND, THREAD, SYSVSEM, SETTLS,
# PARENT_SETTID and CHILD_CLEARTID, and *no* exit signal or other flags.
THREAD_FLAGS = 0x100|0x200|0x400|0x800|0x10000|0x40000|0x80000|0x100000|0x200000
FORBID = ("fork","vfork","execve","execveat","unshare","setns","setrlimit",
          "io_uring_setup","io_uring_enter","io_uring_register","ptrace","pidfd_getfd",
          "process_vm_writev","socket","socketpair","connect","bpf","userfaultfd",
          "setuid","setgid","setresuid","setresgid","setreuid","setregid","setfsuid",
          "setfsgid","capset","seccomp","sched_setaffinity")
LIBC = C.CDLL(None,use_errno=True)
LIBC.prctl.restype=I
LIBC.prctl.argtypes=[I,C.c_ulong,C.c_ulong,C.c_ulong,C.c_ulong]
LIBC.syscall.restype=C.c_long
PR_SET_PDEATHSIG,PR_GET_PDEATHSIG,PR_SET_DUMPABLE=1,2,4
PR_SET_NO_NEW_PRIVS,PR_GET_NO_NEW_PRIVS,PR_GET_SECCOMP,PR_SET_SECCOMP=38,39,21,22
GUARD = None


def need(good,why):
    if not good:
        raise ValueError(why)


def require_platform():
    need(sys.platform=="linux" and os.uname().machine=="x86_64" and C.sizeof(P)==8 and
         sys.implementation.name=="cpython" and sys.version_info[:2]==(3,12)
         and sys.byteorder=="little" and os.sysconf("SC_PAGESIZE")==4096,
         "requires native x86_64 Linux CPython 3.12 / 4096-byte pages")
    need(sys.dont_write_bytecode and __debug__ and sys.flags.isolated and sys.flags.no_site
         and sys.pycache_prefix=="/dev/null" and not any(k.startswith(("LD_","DYLD_"))
                                                        for k in os.environ),
         "use a clean loader environment and python -I -B -S -X pycache_prefix=/dev/null")
    need(Path(sys.executable).samefile("/proc/self/exe"),"interpreter image mismatch")


def prctl(opt,arg=0):
    r=LIBC.prctl(opt,arg,0,0,0)
    if r<0:
        raise OSError(C.get_errno(),"prctl failed")
    return r


def read_proc(pid="self"):
    return {k.strip():v.strip() for line in Path(f"/proc/{pid}/status").read_text().splitlines()
            for k,sep,v in (line.partition(":"),) if sep}


def count_bytes(status,name):
    n,unit=status[name].split()
    need(unit=="kB" and n.isdigit(),"unrecognized proc memory field")
    return 1024*int(n)


def memory():
    s=read_proc()
    usage=resource.getrusage(resource.RUSAGE_SELF)
    d=dict(vm_peak_bytes=count_bytes(s,"VmPeak"),vm_size_bytes=count_bytes(s,"VmSize"),
           vm_hwm_bytes=count_bytes(s,"VmHWM"),vm_rss_bytes=count_bytes(s,"VmRSS"),
           max_rss_bytes=usage.ru_maxrss*1024,threads=int(s["Threads"]))
    need(0<d["vm_size_bytes"]<=d["vm_peak_bytes"]<=LIMIT and
         0<d["vm_rss_bytes"]<=d["vm_hwm_bytes"] and d["max_rss_bytes"]>0,
         "invalid native resource observation")
    return d


def env_guard():
    need(all(os.environ.get(k)==v for k,v in ENV.items()) and
         not any(os.environ.get(k) for k in ("PYTHONPATH","PYTHONHOME","PYTHONOPTIMIZE",
               "TORCH_FORCE_NO_WEIGHTS_ONLY_LOAD","LD_PRELOAD","LD_LIBRARY_PATH")),
         "worker thread or loader environment changed")


class Compare(C.Structure):
    _fields_=[("arg",U),("op",I),("a",D),("b",D)]


def install_filter():
    # libseccomp emits native-ABI checks, including the x32 discriminator.
    # Never add alternate architectures. Unsupported syscalls or API fail closed.
    lib=C.CDLL("libseccomp.so.2",use_errno=True)
    def bind(name,r,*args):
        fn=getattr(lib,"seccomp_"+name)
        fn.argtypes=list(args)
        fn.restype=r
        return fn
    arch=bind("arch_native",U)()
    api=bind("api_get",U)()
    need(arch==0xc000003e and api>=3 and C.sizeof(Compare)==24,"libseccomp ABI unsupported")
    attr=bind("attr_set",I,P,U,U)
    add=bind("rule_add_exact_array",I,P,U,I,U,C.POINTER(Compare))
    resolve=bind("syscall_resolve_name",I,C.c_char_p)
    release=bind("release",None,P)
    load=bind("load",I,P)
    export=bind("export_bpf",I,P,I)
    ctx=bind("init",P,U)(0x7fff0000)  # SCMP_ACT_ALLOW
    need(bool(ctx),"seccomp_init failed")
    try:
        need(attr(ctx,2,0x80000000)==0 and attr(ctx,3,1)==0 and attr(ctx,4,1)==0,
             "require KILL_PROCESS on foreign ABI, NO_NEW_PRIVS and TSYNC")
        def block(name,compare=None,code=errno.EPERM):
            nr=resolve(name.encode("ascii"))
            need(nr>=0, "unknown native syscall "+name)
            cmp_arg=C.byref(compare) if compare is not None else None
            need(add(ctx,0x00050000|code,nr,int(compare is not None),cmp_arg)==0,
                 "seccomp rule rejected: "+name)
        for name in FORBID:
            block(name)
        # clone3's flags are behind a pointer and cannot be checked here.
        # ENOSYS is deliberate: glibc then uses the exact native clone ABI.
        block("clone3",code=errno.ENOSYS)
        block("clone",Compare(0,1,THREAD_FLAGS,0))  # SCMP_CMP_NE
        block("prlimit64",Compare(2,1,0,0))  # no limit writes, even from a new thread
        for opt in (PR_SET_PDEATHSIG,PR_SET_DUMPABLE,PR_SET_SECCOMP):
            block("prctl",Compare(0,7,0xffffffff,opt))  # option is int
        fd=os.memfd_create("v2j-native-filter",os.MFD_CLOEXEC)
        try:
            need(export(ctx,fd)==0,"cannot export installed policy")
            os.lseek(fd,0,0)
            data=os.read(fd,65536)
            need(0<len(data)<65536 and len(data)%8==0,"invalid cBPF export")
        finally:
            os.close(fd)
        need(load(ctx)==0,"seccomp_load failed")
        return dict(seccomp_filter=True,seccomp_api=api,seccomp_arch=arch,
                    seccomp_bpf_sha256=hashlib.sha256(data).hexdigest(),threads_only=True,
                    clone_flags_exact=THREAD_FLAGS,clone3_errno=errno.ENOSYS,
                    fork_exec_errno=errno.EPERM,tsync=True)
    finally:
        release(ctx)


def current_guards():
    need(GUARD is not None,"not a guarded process")
    s=read_proc()
    env_guard()
    n=I()
    prctl(PR_GET_PDEATHSIG,C.addressof(n))
    need(n.value==signal.SIGKILL and os.getppid()==GUARD["controller_pid"] and
         os.getpid()==GUARD["worker_pid"] and int(s["Tgid"])==os.getpid() and
         int(s["TracerPid"])==0 and int(s["CapEff"],16)==0 and int(s["CapPrm"],16)==0 and
         int(s["NoNewPrivs"])==prctl(PR_GET_NO_NEW_PRIVS)==1 and
         int(s["Seccomp"])==prctl(PR_GET_SECCOMP)==2 and
         int(s["Seccomp_filters"])==GUARD["filter_count_after"] and
         resource.getrlimit(resource.RLIMIT_AS)==(LIMIT,LIMIT),"lost native process guard")
    need(sorted(os.sched_getaffinity(0))==GUARD["affinity"],"worker affinity changed")
    # Works even when CONFIG_CHECKPOINT_RESTORE hides /proc/TID/children.
    # __WALL includes clone children; ECHILD rather than a WNOHANG null result
    # is required. No children are created by the worker, even inside Torch.
    try:
        os.waitid(os.P_ALL,0,os.WEXITED|os.WNOHANG|os.WNOWAIT|0x40000000)
    except ChildProcessError:
        pass
    else:
        raise RuntimeError("worker child detected")
    return memory()


def activate(parent):
    global GUARD
    need(GUARD is None and os.getppid()==parent and parent>0,"invalid worker parent")
    require_platform()
    env_guard()
    need(not any(k in sys.modules for k in ("torch","numpy","scipy","site","research")),
         "unguarded third-party import")
    s=read_proc()
    need(int(s["Threads"])==1 and os.getuid()!=0 and int(s["CapEff"],16)==0 and
         int(s["CapPrm"],16)==0 and int(s["TracerPid"])==0,"privileged, traced or multithreaded bootstrap")
    need(resource.getrlimit(resource.RLIMIT_AS)==(LIMIT,LIMIT),"RLIMIT_AS did not bind before startup")
    prctl(PR_SET_PDEATHSIG,signal.SIGKILL)
    need(os.getppid()==parent,"lost controller while attaching")
    prctl(PR_SET_NO_NEW_PRIVS,1)
    affinity=sorted(os.sched_getaffinity(0))[:4]
    need(len(affinity)==4,"four available CPUs required")
    os.sched_setaffinity(0,affinity)
    audit=install_filter()
    prior=int(s["Seccomp_filters"])
    GUARD=dict(**audit,affinity=affinity,worker_pid=os.getpid(),controller_pid=parent,preimport_guard=True,
               rlimit_as_soft_bytes=LIMIT,rlimit_as_hard_bytes=LIMIT,filter_count_before=prior,
               filter_count_after=prior+1,kill_on_parent_exit=True,environment=ENV)
    GUARD["startup"]=current_guards()
    return GUARD


def demonstrates_denials():
    """Synthetic only. No valid exec target. Unexpected fork child exits immediately."""
    import threading
    current_guards()
    def denied(fn,expected):
        try:
            r=fn()
        except OSError as e:
            need(e.errno==expected,"unexpected error from denial probe")
            return e.errno
        if r==0:
            os._exit(87)
        if isinstance(r,int) and r>0:
            os.waitpid(r,0)
        raise RuntimeError("child creation unexpectedly succeeded")
    def raw(n,*args):
        C.set_errno(0)
        rc=LIBC.syscall(n,*args)
        return C.get_errno() if rc==-1 else 0
    def probes():
        # Invalid arguments would yield EFAULT/EINVAL on an unfiltered ABI.
        return dict(clone3=raw(435,0,0),clone_invalid=raw(56,C.c_ulong(0x800),0,0,0,0),
                    execve=raw(59,0,0,0),execveat=raw(322,-1,0,0,0,0),
                    prlimit_write=raw(302,0,resource.RLIMIT_AS,1,0),
                    parent_death_reset=raw(157,PR_SET_PDEATHSIG,0,0,0,0))
    expected={"clone3":errno.ENOSYS,**{k:errno.EPERM for k in
              ("clone_invalid","execve","execveat","prlimit_write","parent_death_reset")}}
    need(probes()==expected,"native syscall controls not active")
    out=[]
    def child():
        out.append((os.getpid(),threading.get_native_id(),probes()))
    t=threading.Thread(target=child)
    t.start()
    t.join(5)
    need(not t.is_alive() and len(out)==1 and out[0][0]==os.getpid() and
         out[0][1]!=os.getpid() and out[0][2]==expected,"thread did not inherit guard")
    fork_errno=denied(os.fork,errno.EPERM)
    import mmap
    try:
        impossible=mmap.mmap(-1,LIMIT,flags=mmap.MAP_ANONYMOUS|mmap.MAP_PRIVATE,prot=0)
    except OSError as exc:
        need(exc.errno==errno.ENOMEM,"unexpected over-limit mmap result")
    else:
        impossible.close()
        raise RuntimeError("RLIMIT_AS did not reject oversize mapping")
    current_guards()
    return dict(probes=expected,oversize_mmap_errno=errno.ENOMEM,thread_inherits_guard=True,fork_errno=fork_errno,
                real_thread_created=True)

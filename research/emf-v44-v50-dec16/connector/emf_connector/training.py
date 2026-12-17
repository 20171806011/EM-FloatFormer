# Actual enrolled training math/budgets are separated from operator storage and approvals.
from __future__ import annotations
from dataclasses import dataclass
from collections import Counter
import math,os,resource,random,signal,time
ROOT_N=18
HIST_N=6
REF_N=3
H_ROWS=24
R_ROWS=12
D=896
CLASSES=('P','Q','ABSENT')
ROOTS_PER_STEP=2
TRAIN_N=288
DEV_N=18
HELD_N=72
CONDS=9
EPOCHS=2
STEP_CAP=288
CPU_CAP=4
MEM_CAP=12*1024**3
WALL_CAP_S=7200
PARAMETERS=59569
MARGIN=1.
MARGIN_COEFFICIENT=.5
EXACT_MODEL_SEED=4901
CONDITIONS=('flat20','flat8','clock8','clock12','clock6','clock10','offgrid8','sweep8','pulse8')

def demand(ok,msg):
    if not ok:raise ValueError(msg)

class HardStop(RuntimeError):pass

@dataclass(frozen=True)
class FutureOptimizer:
    # No inferred defaults: caller supplies exact independently locked values.
    sampler_seed:int
    optimizer:str
    learning_rate:float
    weight_decay:float
    gradient_clip_norm:float | None=None

@dataclass(frozen=True)
class TrainRoot:
    key:str
    condition:str
    split:str='train'

@dataclass(frozen=True)
class ProjectedRoot:
    root:TrainRoot
    uid:tuple[str,...]
    hi:object
    ri:object
    H:object
    R:object
    y:object

def configure_cpu(strict=True):
    # Restrict all numerical runtimes before importing torch. This is NOT a
    # CPU substitute for a GPU runtime; the build must not support CUDA/HIP.
    os.environ.update(CUDA_VISIBLE_DEVICES='',OMP_NUM_THREADS='4',MKL_NUM_THREADS='4',
                      OPENBLAS_NUM_THREADS='4',NUMEXPR_NUM_THREADS='4',VECLIB_MAXIMUM_THREADS='4',
                      PYTHONDONTWRITEBYTECODE='1')
    cpu=sorted(os.sched_getaffinity(0))
    try:
        os.sched_setaffinity(0,set(cpu[:CPU_CAP]))
    except OSError:
        if strict:raise
    active=sorted(os.sched_getaffinity(0))
    if strict:demand(1<=len(active)<=CPU_CAP,'hard CPU affinity cap unavailable')
    soft,hard=resource.getrlimit(resource.RLIMIT_AS)
    upper=min([MEM_CAP]+[v for v in (soft,hard) if v!=resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS,(upper,hard))
    import torch as t
    demand(t.version.cuda is None and t.version.hip is None,'expected the existing CPU-only torch runtime')
    t.set_num_threads(min(CPU_CAP,len(active)))
    t.set_num_interop_threads(1)
    t.use_deterministic_algorithms(True)
    return t,active,upper

class Budget:
    def __init__(self, seconds=WALL_CAP_S, activate=False):
        demand(0<seconds<=WALL_CAP_S,'wall budget cannot be relaxed')
        self.begin=time.monotonic()
        self.seconds=seconds
        self.expire=self.begin+seconds
        self.active=activate
        self.old=None
    def __enter__(self):
        if self.active:
            def alarm(_s,_f):raise HardStop('7200-second real-time ceiling')
            self.old=signal.signal(signal.SIGALRM,alarm)
            signal.setitimer(signal.ITIMER_REAL,max(0,self.expire-time.monotonic()))
        self.check()
        return self
    def __exit__(self,*args):
        if self.active:
            signal.setitimer(signal.ITIMER_REAL,0)
            signal.signal(signal.SIGALRM,self.old)
    def check(self):
        if time.monotonic()>=self.expire:raise HardStop('wall ceiling exceeded')
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024>MEM_CAP:
            raise HardStop('12 GiB memory ceiling exceeded')
    def seconds_used(self):return time.monotonic()-self.begin

class FrozenProjection:
    """Pass-through V42 83D->896D connector. No Qwen load, gradient or update."""
    def __init__(self,t,path):
        from safetensors import safe_open
        self.t=t
        self.linear=t.nn.Linear(83,D,device='cpu',dtype=t.float32)
        with safe_open(path,framework='pt',device='cpu') as src:
            state={k.removeprefix('connector.'):src.get_tensor(k) for k in src.keys()}
        self.linear.load_state_dict(state,strict=True,assign=True)
        self.linear.requires_grad_(False).eval()
        self.completed_roots=0
        self.observations_projected=0
        demand(all(not p.requires_grad and p.device.type=='cpu' and p.dtype==t.float32
                   for p in self.linear.parameters()),'projection is not the existing CPU FP32 frozen connector')
    def one(self,x,w,expected_pages):
        t=self.t
        demand(x.shape==(expected_pages,3,12,83) and w.shape==(expected_pages,3)
              and x.dtype==w.dtype==t.float32 and x.device.type==w.device.type=='cpu',
              'frozen physical features have wrong shape/dtype')
        demand(bool(t.isfinite(x).all() and t.isfinite(w).all()),'nonfinite physical input')
        v=(.13*t.tanh(self.linear(x))*w[:,:,None,None]).sum(dim=1).reshape(-1,D)
        demand(v.shape==(expected_pages*12,D) and bool(t.isfinite(v).all()),'invalid actual frozen FP32 projection')
        return v
    def project_root(self,d):
        t=self.t
        mx,mw,rx,rw=(t.as_tensor(d[k],device='cpu') for k in ('main_x','main_w','ref_x','ref_w'))
        demand(mx.shape==(6,2,3,12,83) and mw.shape==(6,2,3) and rx.shape==(3,1,3,12,83) and rw.shape==(3,1,3),
               'input must preserve six full old histories and three late references')
        threads=t.get_num_threads()
        t.set_num_threads(1)
        try:
            # Same unbatched FP32 physical projection used before; each history
            # is encoded once without reference/label access. No half-slicing.
            with t.no_grad():
                H=t.stack([self.one(mx[j],mw[j],2) for j in range(HIST_N)])
                R=t.stack([self.one(rx[j],rw[j],1) for j in range(REF_N)])
        finally:t.set_num_threads(threads)
        self.completed_roots+=1
        self.observations_projected+=HIST_N+REF_N
        return H,R

def validate_root(t,d,expected_split, validate_labels=True):
    demand(type(d) is ProjectedRoot and d.root.split==expected_split and
           len(d.uid)==len(set(d.uid))==ROOT_N,'not a complete unique correctly scoped root')
    demand(d.H.shape==(6,24,D) and d.R.shape==(3,12,D) and
           all(k.device.type=='cpu' and k.dtype==t.float32 and not k.requires_grad and bool(t.isfinite(k).all())
               for k in (d.H,d.R)),'need the full frozen CPU FP32 arrays')
    demand(d.hi.shape==d.ri.shape==(ROOT_N,) and d.hi.dtype==d.ri.dtype==t.long and
           d.hi.device.type==d.ri.device.type=='cpu' and
           set(zip(d.hi.tolist(),d.ri.tolist()))=={(h,r) for h in range(HIST_N) for r in range(REF_N)},
           'missing, duplicated, or unapproved history/reference combinations')
    if validate_labels:
        demand(d.y.shape==(ROOT_N,) and d.y.dtype==t.long and d.y.device.type=='cpu' and
               Counter(d.y.tolist())=={0:6,1:6,2:6},'each train/dev root must be balanced over P/Q/ABSENT')
    return d

def forward_root(t,m,d):
    # Only H and R are fed. UIDs, condition, y and pair indices never enter the comparator.
    H=d.H.index_select(0,d.hi)
    R=d.R.index_select(0,d.ri)
    y=m(H,R)
    demand(y.shape==(ROOT_N,3) and y.dtype==t.float32 and y.device.type=='cpu',
           'comparator did not emit actual [18,P/Q/ABSENT] FP32 scores')
    demand(bool(t.isfinite(y).all()) and bool(t.all(y[:,2]==0)),
           'nonfinite or non-fixed NULL logit')
    return y

def paired_ce_worst_margin(t,logits,y):
    """Mean over complete roots; CE18 + .5*worst unit hinge per root."""
    from torch.nn import functional as F
    demand(logits.ndim==3 and logits.shape[1:]==(ROOT_N,3) and y.shape==logits.shape[:2],
           'loss consumes rectangular full roots, never individually mixed cells')
    demand(y.device.type=='cpu' and y.dtype==t.long and bool((y>=0).all() and (y<3).all()),
           'illegal supervised label')
    demand(bool(t.isfinite(logits).all()),'nonfinite score')
    nr=logits.shape[0]
    ce=F.cross_entropy(logits.reshape(-1,3),y.reshape(-1),reduction='none').reshape(nr,ROOT_N).mean(-1)
    chosen=logits.gather(-1,y[...,None]).squeeze(-1)
    other=logits.masked_fill(F.one_hot(y,num_classes=3).bool(),-float('inf')).amax(-1)
    worst=(MARGIN-chosen+other).clamp_min(0).amax(-1)
    each=ce+MARGIN_COEFFICIENT*worst
    demand(bool(t.isfinite(each).all()),'nonfinite paired objective')
    return each.mean(),{'root_ce':ce,'root_worst_hinge':worst,'root_loss':each}

def strict_top1(t,logits):
    demand(logits.shape[-1]==3 and bool(t.isfinite(logits).all()),'cannot grade bad logits')
    mx=logits.max(dim=-1,keepdim=True).values
    ties=(logits==mx).sum(dim=-1)!=1
    return logits.argmax(-1).masked_fill(ties,-1)

def train_schedule(roots,sampler_seed):
    roster=tuple(roots)
    demand(len(roster)==TRAIN_N and len({r.key for r in roster})==TRAIN_N and
           all(type(r) is TrainRoot and r.split=='train' for r in roster),
           '288 unique train roots only; no development or held readers')
    counts=Counter(r.condition for r in roster)
    demand(len(counts)==CONDS and set(counts.values())=={TRAIN_N//CONDS},'32/condition train roster required')
    rng=random.Random(sampler_seed)
    for ep in range(EPOCHS):
        a=list(roster);rng.shuffle(a)
        for k in range(0,TRAIN_N,ROOTS_PER_STEP):
            yield ep,tuple(a[k:k+ROOTS_PER_STEP])

def prereg_development_gate(per_condition,root_n=DEV_N,total_min=16,condition_min=1):
    """Aggregate-only utility. The separate auditor owns the private dev scorer."""
    demand(root_n==DEV_N and total_min==16 and condition_min==1 and len(per_condition)==CONDS,
           'development gate may not be relaxed or swapped for a different split')
    demand(all(set(q)=={'correct_roots','n_roots'} and q['n_roots']==2 and
               type(q['correct_roots']) is int and 0<=q['correct_roots']<=2 for q in per_condition.values()),
           'need nine exact independent 2-root development counts')
    correct=sum(q['correct_roots'] for q in per_condition.values())
    return dict(eligible=correct>=16 and all(q['correct_roots']>=1 for q in per_condition.values()),
                complete_roots_correct=correct,dev_roots=18,one_terminal_candidate_only=True,
                held_evaluation_consumed=False)

LOCKED_OPTIMIZER=FutureOptimizer(4902,'AdamW',.001,.0001,1.0)
@dataclass(frozen=True)
class RoutedRoot:
    old:ProjectedRoot
    slot_mask:object

def physical_masks(t,a,x,w):
    from numpy import ndarray,bool_
    # Crucial: function is called before late R or supervision is read; it
    # sees no index/UID, neither answer nor physical truth slots.
    d=a.derive_v39_slot_mask(x,w)
    # Only a Boolean slot mask is returned: no coordinates, target or metadata.
    if isinstance(d,ndarray):
        demand(d.dtype==bool_,'routing masks must be real boolean physical memberships')
        mask=t.from_numpy(d)
    else:
        demand(t.is_tensor(d) and d.dtype==t.bool and d.device.type=='cpu','invalid physical boolean routing type')
        mask=d
    demand(mask.shape==(6,2,24) and bool(mask.any(dim=-1).all()) and
           not bool((mask[:,0]&mask[:,1]).any()),'missing/ambiguous/overlapping physical slot support; no fallback')
    demand(bool(mask.any(dim=1).all()),'incomplete support would also change V49 all-row matching; stop instead of changing it')
    return mask.contiguous().clone()

def q50(t,m,d):
    q=d.old
    H=q.H.index_select(0,q.hi)
    R=q.R.index_select(0,q.ri)
    slots=d.slot_mask.index_select(0,q.hi)
    z=m(H,R,slot_mask=slots)
    demand(z.shape==(18,3) and z.dtype==t.float32 and z.device.type=='cpu' and
           bool(t.isfinite(z).all()) and bool((z[:,2]==0).all()),
           'bad V50 comparator output: P,Q,fixed zero ABSENT')
    return z

def fit_complete_roots(t, model, roster, read_root, *, routed=False, frozen_connector=None):
    """Identical locked optimizer/loss/root schedule using supplied, lawful data.

    Operator must validate corpus provenance and split separation outside this
    portable adapter. Frozen input observations are read once. The returned
    endpoint is the only candidate (never selects a development checkpoint).
    """
    demand(len(os.sched_getaffinity(0))<=CPU_CAP and t.get_num_threads()<=CPU_CAP and
           t.version.cuda is None and t.version.hip is None,'use configure_cpu() before importing PyTorch')
    demand(sum(p.numel() for p in model.parameters())==PARAMETERS and
           all(p.device.type=='cpu' and p.dtype==t.float32 and p.requires_grad for p in model.parameters()),
           'wrong comparator parameter budget or dtype')
    roster=tuple(roster)
    p=LOCKED_OPTIMIZER
    step=0
    cache={}
    orig=tuple(frozen_connector.linear.parameters()) if frozen_connector is not None else ()
    before=[v.detach().clone() for v in orig]
    demand(all(not v.requires_grad for v in orig) and
           not {id(v) for v in orig}.intersection(id(v) for v in model.parameters()),'connector not frozen')
    with Budget(activate=True) as budget:
        if routed:
            for d in roster:
                z=read_root(d)
                o=validate_root(t,z.old,'train')
                demand(o.root==d and bool(z.slot_mask.any(1).all()),'incomplete physical slots')
                cache[d.key]=z
                budget.check()
        model.train()
        opt=t.optim.AdamW(model.parameters(),lr=p.learning_rate,weight_decay=p.weight_decay,
                          betas=(.9,.999),eps=1e-8,foreach=False,fused=False,amsgrad=False)
        for _,batch in train_schedule(roster,p.sampler_seed):
            budget.check()
            ds=[]
            for d in batch:
                if d.key not in cache:
                    z=validate_root(t,read_root(d),'train')
                    demand(z.root==d,'root mismatch')
                    cache[d.key]=z
                ds.append(cache[d.key])
            src=[z.old if routed else z for z in ds]
            demand(len({uid for z in src for uid in z.uid})==36,'need two unique complete roots')
            opt.zero_grad(set_to_none=True)
            scores=t.stack([q50(t,model,z) if routed else forward_root(t,model,z) for z in ds])
            loss,_=paired_ce_worst_margin(t,scores,t.stack([z.y for z in src]))
            loss.backward()
            demand(all(v.grad is not None and bool(t.isfinite(v.grad).all()) for v in model.parameters()),'bad gradient')
            t.nn.utils.clip_grad_norm_(model.parameters(),p.gradient_clip_norm,error_if_nonfinite=True)
            budget.check()
            opt.step();step+=1
            demand(all(bool(t.isfinite(v).all()) for v in model.parameters()),'bad update')
        demand(step==STEP_CAP and len(cache)==TRAIN_N,'fixed endpoint not completed')
        if orig:
            demand(all(v.grad is None and t.equal(v.detach().contiguous().view(t.uint8),old.contiguous().view(t.uint8))
                       for v,old in zip(orig,before,strict=True)),'connector changed')
    model.eval()
    return model

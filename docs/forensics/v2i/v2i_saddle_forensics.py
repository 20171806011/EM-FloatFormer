"""Stage 14 V2-I, diagnostic history only. Run this script once, with python -B.
The only persistent output is the adjacent .json. TemporaryFile mappings are
closed between endpoints. No input/score on P or H enters train() or choose().
"""
from __future__ import annotations
import ctypes, gc, hashlib, json, math, mmap, os, shutil, statistics, subprocess, sys
import tempfile, time, traceback, uuid
from contextlib import contextmanager, ExitStack
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve()
OUT = HERE.with_suffix('.json')
REPO = Path(r'<USER_HOME>\.gemini\antigravity\scratch\EM-FloatFormer')
ROOT = REPO/'research'/'stage14_open_signal'
HEAD = '752cc0fb4d07cda18037d384f1cf9a86aa44be0e'
LIMIT = 2_999_984_128
ENV = dict(OMP_NUM_THREADS='4', MKL_NUM_THREADS='4', OPENBLAS_NUM_THREADS='1',
           PYTHONDONTWRITEBYTECODE='1', PYTEST_DISABLE_PLUGIN_AUTOLOAD='1')
SEEDS = (2241900,2242900,2243900,2244900,2245900)
AMP, PHASE = 'amplitude_ordering','continuous_c5_phase'
TRAIN, P, H = 'phase2_probe_train','phase2_promotion','phase2_heldout_tpl'
C25, S1, S2 = 'v2f_ext_c_g025','v2h_s1','v2h_s2'
EPOCHS = tuple(range(0,41,4))
F,R,W = 'fwd_both_correct','rev_both_correct','worst_orientation_both_correct'
BASE = ('A0','A1','A2','A3')
PROTOCOL = dict(design='A', mode='full116', classification='DIAGNOSTIC_HISTORY_ONLY',
    role_seed=SEEDS[0], seeds=SEEDS, data_seeds={TRAIN:2241000,P:2341000,H:2441000},
    pairs={TRAIN:2048,P:512,H:512}, parts={'1':24,'2_amp':4,'2_phase':12,'optional_A4':6,'optional_phase_s1':6},
    seeds_scope='only reader draw and randperm; no new data or independent confirmation',
    params={AMP:232193,PHASE:232322}, steps=1280, batch_size=128, epochs=40, clip_norm=1.0,
    reader='CalibratedPhase1ShallowProbe(2560, out_dim, coord_dim=17)',
    training='FP32, AdamW, lr=.001, cosine eta_min=.00005; fixed paired swap schedule',
    calibration='phase2_probe_train only; label-free; original batch size 256',
    configs=dict(A0='fit_a with passive instrumentation',
        A1='A0 + zero tok_proj.bias and no decay on ndim<2, norm or bias, .01 otherwise',
        A2='A1 + W_coord *= alpha, scale=1',
        A3='A2 + pool_queries x10 and 64 updates at .001*step/64 then CosineAnnealingLR(1216)',
        A4='A3 with only pool_queries x50 instead of x10 (initial std 1.0)'),
    selection='AMP epoch-40 online train only, both arms x first three seeds. First A1..A3 with all six mean BCE<=.05 and >=.95 fraction y_signed*logit>=1, else test A4. If none eligible use diagnostic fallback maximizing clean count then minimizing worst then mean BCE, then simplicity. Never use evaluation for selection.',
    optional_phase_s1='include A0 second seed and selected five if mean per fit time of 12 required phase fits <=300 s (extra estimated <=30 min)',
    checkpoints=EPOCHS, diagnostics='epoch 0 = first scheduled train batch before update, then last minibatch pre-update loss and total grad norm before clipping; epoch>0 weights after update, epoch means online. Train_final_loss like fit_a, not epoch mean.',
    trajectories='AMP: replay frozen in-memory snapshots after all 1280 updates, eval/no_grad. PHASE: final only.',
    evaluation='FP32 reader, FP32 or once BF16 RNE tokens per orientation. Original evaluate, odd_bias and chronology. Never score an odd projection as native. d_std is population SD over 1024 members (sine axis for phase).',
    controls='query-only: zero packet. Chronological: reuse earlier-first result for both roles. AMP W is structurally zero.',
    memory='Shared TemporaryFile-backed FP32 mappings; only active arm mapped. Kernel private commit cap, not RSS.',
    encoder_updates=0, phase3a_admitted=False, gpu_spend_usd=0.0)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def dumps(obj):
    return json.dumps(obj,ensure_ascii=True,allow_nan=False,separators=(',',':')).encode('ascii')


def repo_check():
    def git(*args):
        return subprocess.check_output(['git','--no-optional-locks','-C',str(REPO),*args],
            env={**os.environ,'GIT_OPTIONAL_LOCKS':'0'}, text=True).strip()
    ans = dict(head=git('rev-parse','HEAD'), status=git('status','--porcelain=v1','-unormal'),
        diff=git('diff','--no-ext-diff','--exit-code'), cached=git('diff','--cached','--no-ext-diff','--exit-code'))
    if ans != dict(head=HEAD,status='?? research/stage11_pilot/',diff='',cached=''):
        raise RuntimeError(f'workspace guard: {ans}')
    return ans


def guarded_child():
    import _winapi as win, win32job as j, win32process as proc
    name = 'V2I_' + uuid.uuid4().hex
    job = j.CreateJobObject(None,name)
    cls = j.JobObjectExtendedLimitInformation
    info = j.QueryInformationJobObject(job,cls)
    flags = (j.JOB_OBJECT_LIMIT_PROCESS_MEMORY | j.JOB_OBJECT_LIMIT_JOB_MEMORY | j.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE)
    info['BasicLimitInformation']['LimitFlags'] |= flags
    info['ProcessMemoryLimit'] = info['JobMemoryLimit'] = LIMIT
    j.SetInformationJobObject(job,cls,info)
    env = {**os.environ,**ENV,'V2I_JOB':name,'GIT_OPTIONAL_LOCKS':'0'}
    cmd = subprocess.list2cmdline([sys.executable,'-B','-u',str(HERE),'--worker'])
    si = subprocess.STARTUPINFO()
    hp,ht,pid,_ = win.CreateProcess(sys.executable,cmd,None,None,False,proc.CREATE_SUSPENDED,env,str(HERE.parent),si)
    try:
        j.AssignProcessToJobObject(job,hp)
        check = j.QueryInformationJobObject(job,cls)
        if not (j.IsProcessInJob(hp,job) and check['ProcessMemoryLimit']==check['JobMemoryLimit']==LIMIT
                and check['BasicLimitInformation']['LimitFlags'] & flags == flags):
            raise RuntimeError('kernel guard rejected before ResumeThread')
        if proc.ResumeThread(ht)!=1:
            raise RuntimeError('bad suspend count')
        while win.WaitForSingleObject(hp,1000)==win.WAIT_TIMEOUT:
            pass
        code = win.GetExitCodeProcess(hp)
        times = [ctypes.c_uint64() for _ in range(4)]
        timer = ctypes.WinDLL('kernel32',use_last_error=True).GetProcessTimes
        if not timer(ctypes.c_void_p(hp),*(ctypes.byref(v) for v in times)):
            raise ctypes.WinError(ctypes.get_last_error())
        m = proc.GetProcessMemoryInfo(hp)
        info = j.QueryInformationJobObject(job,cls)
        return dict(exit_code=code,worker_pid=pid,wall_time_s=(times[1].value-times[0].value)/1e7,
            cpu_time_s=(times[2].value+times[3].value)/1e7, PeakPagefileUsage=m['PeakPagefileUsage'],
            PeakWorkingSetSize=m['PeakWorkingSetSize'], PeakJobMemoryUsed=info['PeakJobMemoryUsed'],
            PeakProcessMemoryUsed=info['PeakProcessMemoryUsed'], process_and_job_commit_limit_bytes=LIMIT,
            attached_suspended=True, sequence=['CREATE_SUSPENDED','AssignProcessToJobObject','ResumeThread'],
            environment=ENV)
    except BaseException:
        if win.GetExitCodeProcess(hp)==259:
            win.TerminateProcess(hp,1)
        raise
    finally:
        win.CloseHandle(ht);win.CloseHandle(hp);job.Close()


def guard_worker():
    import win32job as j
    if any(os.environ.get(k)!=v for k,v in ENV.items()) or not sys.dont_write_bytecode:
        raise RuntimeError('bad worker environment')
    h = j.OpenJobObject(4,False,os.environ['V2I_JOB'])
    try:
        x = j.QueryInformationJobObject(h,j.JobObjectExtendedLimitInformation)
        if not j.IsProcessInJob(-1,h) or not x['ProcessMemoryLimit']==x['JobMemoryLimit']==LIMIT:
            raise RuntimeError('refuse unguarded child')
    finally:
        h.Close()


# Update only a small trailing object until a completed fit is appended. No log,
# weight checkpoint, partial file, repository write or rename is needed.
class Journal:
    def __init__(self):
        self.start=time.perf_counter();self.n=0
        self.tail=dict(status='RUNNING',worker_pid=os.getpid(),slices={},selection=None)
        with OUT.open('rb') as f:
            self.pos=f.seek(-3,2)
            assert f.read()==b']}\n'
        self.tick(
            'worker startup')

    def tick(self,event,record=None,**kw):
        self.tail.update(progress=dict(event=event,**kw),worker_wall_s=time.perf_counter()-self.start)
        if 'au' in globals():
            self.tail['peak_private_memory_bytes']=au.peak_private()
        block=b''
        if record is not None:
            block=(b',\n' if self.n else b'\n')+dumps(record)
            self.n+=1
        self.tail['completed_fits']=self.n
        suffix=b'],\n'+dumps(self.tail)[1:]+b'\n'
        with OUT.open('r+b') as f:
            f.seek(self.pos);f.write(block);self.pos+=len(block);f.write(suffix);f.truncate()


def protect(event,args):
    if event in ('socket.connect','socket.getaddrinfo','os.system'):
        raise PermissionError(event)
    if event=='open':
        p,mode,flags=args
        if isinstance(p,(str,bytes)):
            path=os.path.normcase(os.path.abspath(os.fsdecode(p)))
            if 'phase2_fresh1' in path or 'phase2_fresh2' in path:
                raise PermissionError('out of scope')
            if flags & (os.O_WRONLY|os.O_RDWR|os.O_TRUNC|os.O_CREAT|os.O_APPEND):
                if path!=os.path.normcase(str(OUT)) and not flags & os.O_TEMPORARY and path not in (os.path.normcase(tempfile.tempdir),'nul',os.path.normcase(os.path.abspath(os.devnull))):
                    raise PermissionError('non-temporary write denied: '+path)
                if path.startswith(os.path.normcase(str(REPO))+os.sep):
                    raise PermissionError('repository write denied')


def references():
    src=ROOT/'results_phase2_v2'
    vh=src/'phase2_v2h_s1_s2_full116_cpu_audit.json'
    vf=src/'phase2_v2f_4ep_role_cpu_audit.json'
    h=json.loads(vh.read_bytes());f=json.loads(vf.read_bytes())
    hashes={v.name:sha(v) for v in (vh,vf)}
    assert h['reference_sha256'][vf.name]==hashes[vf.name]
    for d in (h,f):
        assert d['status']=='COMPLETE' and d['execution_audit']['exit_code']==0
        assert d['threads']==torch.get_num_threads()==4 and d['torch_version']==str(torch.__version__)
        assert d['protocol']['role_seed']==au.ROLE_SEED==2241900 and d['protocol']['seeds']==au.SEEDS
        assert d['checkpoint_sha256']==h['checkpoint_sha256']
    pins={};refs={}
    for ep,arms in ((AMP,(C25,S1)),(PHASE,(C25,S2,S1))):
        section=h['endpoints'][ep];pins[ep]=section['slices']
        for arm in arms:
            for seed in (SEEDS[:2] if ep==AMP else SEEDS[1:2]):
                if arm==C25 and seed==SEEDS[0]:
                    row=f['endpoints'][ep]['part_b']['full116_qr_plus_'+C25+'_A']; which=vf.name
                else:
                    row=section['full116'][hv.name(arm,seed)];which=vh.name
                assert row['design']=='A' and row['variant']==arm
                refs[ep,arm,seed]=(which,row)
    return hashes,pins,refs,h['checkpoint_sha256'],h['U_sha256'],h['beta_r']


class Cache:
    """Same TemporaryFile/mmap/torch.frombuffer storage as au.mapped.
    The file, not a tensor, stays alive while the other arm runs.
    """
    def __init__(self,stack):
        self.file=stack.enter_context(tempfile.TemporaryFile())
        self.shape=None
    @contextmanager
    def view(self,shape=None):
        if shape is not None:
            assert self.shape is None and shape in ((4096,116,2560),(1024,116,2560))
            self.shape=shape; self.size=math.prod(shape)*4
            self.file.truncate(self.size)
        with mmap.mmap(self.file.fileno(),self.size,access=mmap.ACCESS_WRITE) as mm:
            x=torch.frombuffer(mm,dtype=torch.float32).reshape(self.shape)
            try:
                yield x
            finally:
                del x


def extract(ep,arms,stack,qr,weights,pins,j):
    data={};cache={};seen=set();splits=j.tail['slices'][ep]={}
    assert au.splits(ep)==(TRAIN,P,H)
    for key in (TRAIN,P,H):
        j.tick('extract',endpoint=ep,split=key)
        d,xs=au.generate(ep,key,seen);data[key]=d
        pin=pins[ep][key]; info=splits[key]=d.info
        assert all(v==pin[k] for k,v in info.items())
        assert info['seed']==PROTOCOL['data_seeds'][key] and info['pairs']==PROTOCOL['pairs'][key]
        if key==TRAIN:
            z=au.schedule(d.examples)
            assert au.tensor_hash(z)==pin['roles']['digest']
            info['roles']=pin['roles']
        else:
            info['earlier_first']=[int(e.query_intervals[0][0]<e.query_intervals[1][0]) for e in d.examples]
            assert info['earlier_first']==pin['earlier_first']
        with hv.banks(xs,qr,d) as (raw,h):
            assert info['H_sha256']==pin['H_sha256']
            info['bf16_Ut_inverse']={}
            for arm in arms:
                j.tick('ambient_rows',endpoint=ep,split=key,variant=arm)
                cache[arm,key]=store=Cache(stack)
                # Only substitute the lifetime of the backing file. Use the
                # original projection GEMMs, QR, packet layout and bit checks.
                with patch.object(au.legacy,'mapped',store.view):
                    with au.ambient_rows(au.PACKET,[*raw,h[arm]],weights,d.mask[:,92]) as x:
                        inv=au.round_trip(x[:,au.REL],h[arm],weights[1][au.RECON],weights[0][1][1])
                        assert 0<inv['relative_frobenius']<.01
                        info['bf16_Ut_inverse'][arm]=inv
                        del x
                gc.collect()
        del xs,raw,h,d;gc.collect()
    return data,cache,z


def parameters(model,cfg):
    if cfg=='A0':
        return torch.optim.AdamW(model.parameters(),lr=.001,weight_decay=.01)
    decay=[]; no_decay=[]
    for n,p in model.named_parameters():
        (no_decay if p.ndim<2 or 'bias' in n or 'norm' in n else decay).append(p)
    return torch.optim.AdamW([dict(params=decay,weight_decay=.01),dict(params=no_decay,weight_decay=0.)],lr=.001)


def init_model(ep,x,d,seed,cfg):
    assert d.info['split']==TRAIN and len(x)==4096
    torch.manual_seed(seed)
    m=au.p.CalibratedPhase1ShallowProbe(2560,au.leg._endpoint_out_dim(ep),coord_dim=17)
    assert au.leg.count_trainable_params(m)==PROTOCOL['params'][ep]
    init={'unmodified_bias_rms':float(m.tok_proj.bias.detach().square().mean().sqrt())}
    if cfg!='A0':
        with torch.no_grad():m.tok_proj.bias.zero_()
    calib=au.p.compute_train_only_coord_scale(m,x,d.coords,d.mask,calib_split_id=TRAIN)
    assert calib['calib_split_id']==TRAIN
    alpha=calib['alpha'];m.set_coord_scale(alpha)
    with torch.no_grad():
        if cfg in ('A2','A3','A4'):
            # Check only the reparameterized branch on TRAIN. Arithmetic is
            # equivalent over reals, not necessarily bit-identical in FP32.
            c=d.coords[:128]
            before=m.coord_proj(c)*m.coord_scale
            m.coord_proj.weight.mul_(alpha);m.set_coord_scale(1.)
            after=m.coord_proj(c)
            init['absorb_coord_train128']=dict(bit_equal=torch.equal(before,after),
                max_abs=float((before-after).abs().max()),relative_l2=float((before-after).norm()/before.norm()))
        if cfg in ('A3','A4'):
            m.pool_queries.mul_(10. if cfg=='A3' else 50.)
        init.update(bias_rms=float(m.tok_proj.bias.square().mean().sqrt()),pool_queries_std=float(m.pool_queries.std(unbiased=False)),
                    effective_coord_scale=float(m.coord_scale),bias_over_St=float(m.tok_proj.bias.square().mean().sqrt())/calib['S_t'])
    return m,calib,init


def group_norms(m,grad=False):
    ns={n:float((p.grad if grad else p.detach()).norm()) for n,p in m.named_parameters()}
    for group in ('self_attn','pool_attn','mlp'):
        ns[group+'_weights']=math.sqrt(sum(ns[n]**2 for n,p in m.named_parameters() if n.startswith(group+'.') and p.ndim>=2))
    return ns


def pool_hook(out):
    # Read only the first real train batch, reconstruct its QK probabilities
    # off graph; no second model forward, no RNG and no change to MHA output.
    def hook(layer,args,kwargs):
        with torch.no_grad():
            q,k,_=args;heads=layer.num_heads;hd=layer.head_dim
            wq,wk,_=layer.in_proj_weight.chunk(3);bq,bk,_=layer.in_proj_bias.chunk(3)
            def proj(x,w,b):
                return torch.nn.functional.linear(x,w,b).reshape(len(x),-1,heads,hd).transpose(1,2)
            logits=proj(q,wq,bq)@proj(k,wk,bk).transpose(2,3)/math.sqrt(hd)
            pad=kwargs['key_padding_mask'][:,None,None,:]
            a=logits.masked_fill(pad,-torch.inf).softmax(-1)
            n=(~pad).sum(-1)
            out['pool_first_train_batch']=dict(mean_valid=float(n.float().mean()),
                mean_max_probability=float(a.amax(-1).mean()),mean_effective_tokens=float((1/a.square().sum(-1)).mean()),
                mean_tv_from_uniform=float(.5*(a-(~pad).float()/n[...,None]).abs().sum(-1).mean()))
    return hook


def train(ep,x,d,z,seed,cfg,report):
    m,calib,init=init_model(ep,x,d,seed,cfg)
    y=au.leg._build_targets_tensor(ep,d.examples)
    opt=parameters(m,cfg)
    warm=64 if cfg in ('A3','A4') else 0
    sched=torch.optim.lr_scheduler.CosineAnnealingLR(opt,T_max=1280-warm,eta_min=.00005)
    g=torch.Generator().manual_seed(seed)
    hook=m.pool_attn.register_forward_pre_hook(pool_hook(init),with_kwargs=True)
    tr=[];snaps=[];steps=0;lr_record={};epoch_losses=[]
    def capture(epoch,stats):
        tr.append(dict(epoch=epoch,step=steps,train_loss=val,grad_norm=gn,lr=lr,
            weight_norms=group_norms(m),grad_norms_pre_clip=grads,**stats))
        if ep==AMP and epoch<40:
            snaps.append({n:v.detach().clone() for n,v in m.state_dict().items()})
    for epoch,flags in enumerate(z,1):
        c,t=au.apply_role_permutation(d.coords,y,flags.repeat(2),ep)
        assert torch.equal(c[~d.mask],d.coords[~d.mask])
        losses=[];margins=[];norms=[]
        for idx in torch.randperm(len(x),generator=g).split(128):
            if steps<warm:
                for group in opt.param_groups:group['lr']=.001*(steps+1)/64
            lr=opt.param_groups[0]['lr']
            if steps+1 in (1,32,64,65,128,640,1280):lr_record[steps+1]=lr
            opt.zero_grad(set_to_none=True)
            pred=m(x[idx],c[idx],d.mask[idx]);target=t[idx]
            loss=au.leg._compute_probe_loss(ep,pred,target)
            if not torch.isfinite(loss):raise ValueError('nonfinite A loss')
            loss.backward()
            val=float(loss.detach());losses.append(val)
            if ep==AMP:
                margins.append((pred.detach()*(2*target-1)).reshape(-1))
            take=(steps==0 or (steps+1)%128==0)
            if take:
                grads=group_norms(m,True)
                old=m.coord_proj.weight.detach().clone()
            gn=float(torch.nn.utils.clip_grad_norm_(m.parameters(),1.,error_if_nonfinite=True))
            norms.append(gn)
            if steps==0:
                hook.remove();capture(0,{})
            opt.step()
            if steps>=warm:sched.step()
            steps+=1
            if take:
                delta=m.coord_proj.weight.detach()-old
                wd=old*(lr*.01)
                update=dict(step=steps,actual_l2=float(delta.norm()),nominal_decay_l2=float(wd.norm()),
                    adaptive_l2=float((delta+wd).norm()),effective_delta_l2=float(delta.norm()*m.coord_scale))
                if steps==1:init['coord_update']=update
            del pred,loss
        epoch_losses.append(sum(losses)/len(losses))
        if epoch%4==0:
            stats=dict(epoch_mean_loss=epoch_losses[-1],epoch_mean_grad_norm=sum(norms)/len(norms),
                epoch_n_clipped=sum(v>1. for v in norms),coord_update=update)
            if ep==AMP:
                yy=torch.cat(margins).double()
                stats.update(signed_train_margin_ge1=float((yy>=1).double().mean()),
                    signed_train_margin_median=float(yy.median()),signed_train_margin_mean=float(yy.mean()))
            capture(epoch,stats)
            report(epoch,val,epoch_losses[-1])
    assert steps==1280 and len(tr)==11 and sched.last_epoch==1280-warm
    fit=dict(probe_kind='shallow_with_coords',n_params=au.leg.count_trainable_params(m),total_steps=steps,
        train_final_loss=val,use_coords=True,coord_scale=(calib['alpha'] if cfg in ('A0','A1') else 1.),
        calib=calib,role_sha256=au.tensor_hash(z),init=init,epoch_mean_losses=epoch_losses,lr_used=lr_record,
        lr_after_step_1280=opt.param_groups[0]['lr'])
    return m.eval().requires_grad_(False),fit,tr,snaps


def brief(ep,rec):
    f,r=(np.asarray(rec[q]['outputs'],dtype=np.float64)[:,-1] for q in ('fwd','rev'))
    d=(f-r)/2;a=(f+r)/2
    v={k:rec[k] for k in (F,R,W,'antisymmetry_err')}
    v.update(d_std=float(d.std()),a_mean=float(a.mean()),a_std=float(a.std()),
        median_abs_d=float(np.median(abs(d))),median_abs_a=float(np.median(abs(a))))
    if ep==PHASE:v.update(sin_d_std=v['d_std'],sin_a_mean=v['a_mean'])
    return v


def replay(ep,m,x,d,tr,snaps,loss):
    assert not m.training and d.info['split'] in (P,H)
    key=d.info['split']
    with torch.no_grad():
        if ep==AMP:
            swap,_=au.apply_role_permutation(d.coords,au.leg._build_targets_tensor(ep,d.examples),True,ep)
            assert torch.equal(swap[~d.mask],d.coords[~d.mask])
            final={k:t.clone() for k,t in m.state_dict().items()}
            for cp,state in zip(tr[:-1],snaps,strict=True):
                m.load_state_dict(state)
                f,r=[au.predict(m,x,c,d.mask,bf16=True) for c in (d.coords,swap)]
                rec=au.joint(ep,f,r,d.targets)
                cp.setdefault('bf16',{})[key]=brief(ep,rec)
            m.load_state_dict(final)
        # At epoch 40 reuse the BF16 part of evaluate; never repeat a native
        # orientation or feed (f-r)/2 to the native endpoint decision.
        scores=au.evaluate(ep,m,x,d)
        tr[-1].setdefault('bf16',{})[key]=brief(ep,scores['bf16'])
        for rec in scores.values():
            rec['odd_bias']=hv.odd_bias(ep,rec,d.targets,loss)
            rec.update(brief(ep,rec))
        return scores


def comparison(ep,arm,seed,fit,scores,refs):
    if (ep,arm,seed) not in refs:return None
    source,ref=refs[ep,arm,seed]
    test_fit={k:fit[k]==v for k,v in ref['fit'].items()}
    score_eq={}; counts_eq={}
    for key in (P,H):
        for q in au.PREC:
            base=ref['scores'][key][q];r=scores[key][q]
            score_eq[key+'__'+q]=all(r[k]==v for k,v in base.items())
            counts_eq[key+'__'+q]=all(r[k]==base[k] for k in (F,R,W))
    return dict(source=source,expected_loss=ref['fit']['train_final_loss'],
        exact_all=all(test_fit.values()) and all(score_eq.values()),fit_exact=test_fit,
        all_reference_fields_exact=score_eq,counts_exact=counts_eq)


def fit_once(ep,arm,cfg,seed,part,data,cache,z,refs,j):
    tag=dict(endpoint=ep,variant=arm,config=cfg,seed=seed,part=part)
    start=time.perf_counter()
    j.tick('train',**tag,epoch=0)
    def report(epoch,val,mean):
        j.tick('train',**tag,epoch=epoch,loss=val,mean=mean,seconds=time.perf_counter()-start)
    with cache[arm,TRAIN].view() as x:
        m,fit,tr,snaps=train(ep,x,data[TRAIN],z,seed,cfg,report)
        del x
    gc.collect(); tt=time.perf_counter()-start
    # Neither eval mapping exists during calibration or optimization.
    scores={}
    for key in (P,H):
        j.tick('frozen replay',**tag,split=key,loss=fit['train_final_loss'],train_s=tt)
        with cache[arm,key].view() as x:
            scores[key]=replay(ep,m,x,data[key],tr,snaps,fit['train_final_loss'])
            del x
        gc.collect()
    del m,snaps;gc.collect()
    check=comparison(ep,arm,seed,fit,scores,refs) if cfg=='A0' else None
    row=dict(**tag,fit=fit,trajectory=tr,scores=scores,reference_comparison=check,
        train_s=tt,wall_s=time.perf_counter()-start,peak_private_memory_bytes=au.peak_private())
    j.tick('fit complete',record=row,**tag,seconds=row['wall_s'],loss=fit['train_final_loss'],
           W=[scores[k]['bf16'][W] for k in (P,H)],exact=None if not check else check['exact_all'])
    # Return no evaluation information for intervention selection.
    return dict(mean_loss=tr[-1]['epoch_mean_loss'],margin_rate=tr[-1].get('signed_train_margin_ge1')),row['wall_s']


def choose(train_table):
    rows={}
    for cfg in ('A1','A2','A3','A4'):
        if cfg not in train_table:continue
        values=list(train_table[cfg].values());assert len(values)==6
        v=[r['mean_loss'] for r in values]
        rows[cfg]=dict(clean=sum(r['mean_loss']<=.05 and r['margin_rate']>=.95 for r in values),
            max_mean_loss=max(v),average_mean_loss=statistics.mean(v),min_margin_rate=min(r['margin_rate'] for r in values))
    eligible=[k for k,r in rows.items() if r['clean']==6]
    winner=eligible[0] if eligible else None
    selected=winner or min(rows,key=lambda k:(-rows[k]['clean'],rows[k]['max_mean_loss'],rows[k]['average_mean_loss'],k))
    return dict(train_only=True,table=train_table,aggregate=rows,eligible=eligible,winner=winner,
        extended_config=selected,diagnostic_fallback=winner is None,ran_A4='A4' in rows)


def amplitude(qr,weights,pins,refs,j):
    with ExitStack() as stack:
        data,cache,z=extract(AMP,(C25,S1),stack,qr,weights,pins,j)
        table={}
        def run(arm,cfg,seed,part):
            stats,_=fit_once(AMP,arm,cfg,seed,part,data,cache,z,refs,j)
            if part=='1':table.setdefault(cfg,{})[arm+'__'+str(seed)]=stats
            gc.collect()
        for arm in (C25,S1):
            for cfg in BASE:
                for seed in SEEDS[:3]:run(arm,cfg,seed,'1')
            gc.collect()
        result=choose(table)
        if not result['eligible']:
            for arm in (C25,S1):
                for seed in SEEDS[:3]:run(arm,'A4',seed,'1')
                gc.collect()
            result=choose(table)
        j.tail['selection']=result; cfg=result['extended_config']
        j.tick('AMP train-only selection frozen',config=cfg)
        for arm in (C25,S1):
            for seed in SEEDS[3:]:run(arm,cfg,seed,'2_amp')
            gc.collect()
        cache.clear();data.clear();del z
    return cfg


def phase(qr,weights,pins,refs,j,cfg):
    with ExitStack() as stack:
        data,cache,z=extract(PHASE,(C25,S2,S1),stack,qr,weights,pins,j)
        times=[]
        for arm in (C25,S2,S1):
            if arm==S1:
                assert len(times)==12
                avg=statistics.mean(times)
                j.tail['optional_phase_s1']=dict(required_mean_fit_s=avg,threshold_s=300,included=avg<=300)
                if avg>300:break
            for c,seed in [('A0',SEEDS[1])]+[(cfg,s) for s in SEEDS]:
                _,elapsed=fit_once(PHASE,arm,c,seed,'2_phase',data,cache,z,refs,j)
                times.append(elapsed);gc.collect()
            gc.collect()
        cache.clear();data.clear();del z


def worker(j):
    global torch,np,au,hv
    guard_worker()
    scratch=Path(os.environ['TEMP']).resolve()
    assert scratch.is_dir() and not scratch.is_relative_to(REPO) and shutil.disk_usage(scratch).free>26_000_000_000
    tempfile.tempdir=str(scratch)
    checkpoint_root=Path(os.environ.get('STAGE14_PUBLIC_CACHE_DIR') or scratch/'em_floatformer_stage14_cache').resolve()
    assert not checkpoint_root.is_relative_to(REPO) and (checkpoint_root/'checkpoints'/'phase2_ssl').is_dir()
    sys.addaudithook(protect)
    sys.path.insert(0,str(REPO))
    import torch,numpy as np
    if torch.version.cuda is not None:raise RuntimeError('CPU-only Torch required')
    torch.set_num_threads(4)
    from research.stage14_open_signal import phase2_v2f_4ep_role_audit as au,phase2_v2h_full116_cpu_audit as hv
    assert (au.AMP,au.PHASE,au.TRAIN,au.PROMO,au.HELD,hv.C25,*hv.V2H_VARIANTS)==(AMP,PHASE,TRAIN,P,H,C25,S1,S2)
    assert au.ROLE_SEED==au.FIT_SEED==au.p.PHASE2_PROBE_FIT_SEED==SEEDS[0]
    j.tail.update(device='cpu',threads=torch.get_num_threads(),torch_version=str(torch.__version__),
                  numpy_version=np.__version__,torch_cuda_version=torch.version.cuda,guard_verified=True)
    j.tick('references')
    hashes,pins,refs,checkpoints,uhash,beta=references()
    gc.collect();j.tail.update(reference_sha256=hashes)
    j.tick('verify checkpoint sources')
    src,qr,digests,ortho=au.sources();assert digests==checkpoints
    weights=au.bases(qr,src)
    assert au.tensor_hash(weights[1][au.RECON])==uhash and beta==weights[0][1][1]==float(qr.spec_proj.beta)
    del src;gc.collect()
    j.tail.update(checkpoint_sha256=digests,orthogonality=ortho,U_sha256=uhash,beta_r=beta)
    cfg=amplitude(qr,weights,pins,refs,j)
    gc.collect();j.tick('AMP files closed; start phase',config=cfg)
    phase(qr,weights,pins,refs,j,cfg)
    del qr,weights,pins,refs;gc.collect()
    assert j.n==40+6*int(j.tail['selection']['ran_A4'])+6*int(j.tail['optional_phase_s1']['included'])
    guard_worker();j.tail.update(status='WORKER_COMPLETE',total_updates=j.n*1280)
    j.tick('all fits complete; temporary mappings closed')


def triple(r):return [r[k] for k in (F,R,W)]


def verify(d):
    keys=set();nulls=[];exact=[];chrono=[];stats=[]
    for row in d['fits']:
        ep,arm,c,seed=[row[k] for k in ('endpoint','variant','config','seed')]
        keys.add((ep,arm,c,seed))
        fit=row['fit'];assert fit['n_params']==PROTOCOL['params'][ep] and fit['total_steps']==1280
        assert fit['calib']['calib_split_id']==TRAIN
        assert [(r['epoch'],r['step']) for r in row['trajectory']]==[(e,32*e) for e in EPOCHS]
        if row['reference_comparison']:exact.append(row['reference_comparison']['exact_all'])
        s=dict(endpoint=ep,variant=arm,config=c,seed=seed,loss=fit['train_final_loss'],mean=fit['epoch_mean_losses'][-1])
        for split in (P,H):
            scores=row['scores'][split]
            if ep==AMP:
                for r in row['trajectory']:assert 0<=r['bf16'][split][W]<=512
            assert row['trajectory'][-1]['bf16'][split][W]==scores['bf16'][W]
            for prec in ('fp32','bf16'):
                rec=scores[prec]; b=rec['chronological_baseline'];q=rec['query_only_baseline']
                nulls.append(triple(q)==[0,0,0]);chrono.append(ep!=AMP or b[W]==0)
                assert rec[W]==sum(a & z for a,z in zip(rec['fwd']['pair_pass'],rec['rev']['pair_pass'],strict=True))
                s[('P' if split==P else 'H')+'_'+prec]=dict(FRW=triple(rec),query=triple(q),chrono=triple(b),
                    anti=rec['antisymmetry_err'],odd=rec['odd_bias']['odd_only_both_correct'],d_std=rec['d_std'],a_mean=rec['a_mean'])
        stats.append(s)
    cfg=d['selection']['extended_config'];a4=d['selection']['ran_A4'];opt=d['optional_phase_s1']['included']
    expected={(AMP,a,c,s) for a in (C25,S1) for c in BASE+(('A4',) if a4 else ()) for s in SEEDS[:3]}
    expected.update((AMP,a,cfg,s) for a in (C25,S1) for s in SEEDS[3:])
    for a in ((C25,S2,S1) if opt else (C25,S2)):
        expected.add((PHASE,a,'A0',SEEDS[1]));expected.update((PHASE,a,cfg,s) for s in SEEDS)
    assert expected==keys and len(keys)==len(stats)==d['completed_fits'] and len(exact)==6+int(opt)
    return dict(matrix_verified=True,query_zero=sum(nulls),query_total=len(nulls),amp_chrono_W_zero=all(chrono),
                exact_A0=sum(exact),reference_A0=len(exact),rows=stats)


def parent():
    if not HERE.parent.samefile(Path(r'<LOCAL_BRAIN>/scratch')):
        raise RuntimeError('outside designated work area')
    before=repo_check();history=[]
    if OUT.exists():
        old=json.loads(OUT.read_bytes())
        if old.get('status')!='FAILED' or old.get('fits'):
            raise FileExistsError('do not overwrite a live run or fit evidence')
        history=old.get('prior_launches',[])+[{k:old.get(k) for k in ('script_sha256','error','progress','execution_audit')}]
        del old
    digest=sha(HERE)
    obj=dict(schema='v2i_saddle_forensics_v1',head=HEAD,git_before=before,script_sha256=digest,
             protocol=PROTOCOL,prior_launches=history,launcher_pid=os.getpid(),fits=[])
    OUT.write_bytes(dumps(obj)+b'\n')
    audit=None
    try:
        audit=guarded_child()
        d=json.loads(OUT.read_bytes());d['execution_audit']=audit
        d['git_after']=repo_check();assert d['git_after']==before and sha(HERE)==digest
        if audit['exit_code'] or d.get('status')!='WORKER_COMPLETE':
            raise RuntimeError('worker failed: '+str(audit['exit_code']))
        assert 0<audit['PeakPagefileUsage']<=LIMIT and 0<audit['PeakJobMemoryUsed']<=LIMIT
        d['verification']=verify(d);d['status']='COMPLETE'
    except BaseException:
        d=json.loads(OUT.read_bytes());d.update(status='FAILED',execution_audit=audit,launcher_error=traceback.format_exc())
        OUT.write_bytes(dumps(d)+b'\n');raise
    OUT.write_bytes(dumps(d)+b'\n')
    print(audit,OUT.stat().st_size,sha(OUT))
    for r in d['verification']['rows']:
        print(r['endpoint'],r['variant'],r['config'],r['seed'],r['loss'],r['P_bf16']['FRW'],r['H_bf16']['FRW'])


if __name__=='__main__':
    if os.name!='nt' or not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise RuntimeError('Windows and assertions required')
    if sys.argv[1:]==['--worker']:
        journal=Journal()
        try:worker(journal)
        except BaseException:
            journal.tail.update(status='FAILED',error=traceback.format_exc())
            journal.tick('failure',last=journal.tail['progress']);raise
    elif len(sys.argv)==1:parent()
    else:raise ValueError('no extra arguments')

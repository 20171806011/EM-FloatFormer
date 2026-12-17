"""Scalar/receipt fixtures only; no data generator, model, Torch or waveform."""
import copy
from pathlib import Path
import tempfile
import unittest
import audit42_gpu as a
import eval_inputs42 as e
import eval42_gpu as n

def fp(i):return a.h(str(i).encode())
def native_response(raw, mode):
    return {'raw':raw,'token_ids':[449,151645],'stop':'native_eos'}

def fake_truth(d='wave'):
    if d=='wave':
        names=a.WAVE_LAYOUTS
        at=[[1024,4608],[4608,1024],[1024,6400],[128,4608]]
        lays=[dict(layout=l,at=b,k=[0,1],length=768,parent_sha=fp(l),raw_sha=fp(l+'raw'))
              for l,b in zip(names,at,strict=True)]
        rr=[dict(ref_index=j,family=a.RF_FAMILIES[j//2],target=j%2,capture_sha=fp('ref'+str(j)),
                 code_sha=fp('code'+str(j))) for j in range(10)]
        ad=[dict(target=i,kind=k,capture_sha=fp(k+str(i)),
                 code_sha=rr[i+2]['code_sha'] if k=='positive' else fp('new'+str(i)))
            for i in range(2) for k in ('positive','sham')]
        return dict(id='held-wave-00',domain='wave',condition='flat8',mother=0,
                    root_sha=fp('root'),codes=[x['code_sha'] for x in rr]+[x['code_sha'] for x in ad if x['kind']=='sham'],
                    codes_sha=[x['code_sha'] for x in rr],waves_sha=[x['raw_sha'] for x in lays],
                    refs_sha=[x['capture_sha'] for x in rr],layouts=lays,refs=rr,additions=ad,
                    paired_wrong_mother=1)
    b=[dict(code='A B C D E F G H',bins=[1,1,6,1]),dict(code='I J K L M N O P',bins=[10,10,10,20])]
    f=[dict(code='X B C D E F G H'),dict(code='I J K L Q N O P')]
    cs=[x['code'] for x in b+f]
    rh=[fp(x) for x in cs]
    return dict(id='held-text-00',domain='text',condition='text',mother=0,
                root_sha=fp('text-root'),codes=rh,references_sha=rh,events=b,foils=f,
                mention_orders=[[0,1],[1,0],[0,1],[0,1]])

def text_fixture():
    r=fake_truth('text'); t={}; pred={}
    bins=a.text_truth(r)
    for layout in a.TEXT_LAYOUTS:
        for w in (0,1):
            for mode in ('A1','A2','A3'):
                for j in ((2,3) if mode=='A3' else range(4)):
                    k=f'{layout}:{w}:{mode}:{j}'
                    p0=f'{layout}:{w}:A1:{j}' if mode=='A3' else None
                    msha=fp(layout)
                    gh=fp(layout+'cache')
                    td=dict(family='main',mode=mode,stem=w,slot=j,layout=layout,group=layout,
                            prior=p0,variant='positive' if p0 else None,shape_sha=fp('shape'),
                            main_sha=msha,ref_sha=r['references_sha'][j],append_sha=fp(k+'added') if p0 else None,
                            input_sha=fp(k+'compiled'),prompt_sha=fp((p0 or k)+'prompt'),control_of=None)
                    t[k]=td
                    m=('YES' if mode=='A3' or j<2 else 'NO') if mode!='A2' else (
                         f'PRESENT R{bins[layout][j]:02d}' if j<2 else 'ABSENT NONE')
                    pp=native_response(m,mode)
                    pp.update({q:td[q] for q in a.INTAKE_SHA_FIELDS if q!='shape_sha'})
                    pp.update(fork_id=p0 or k,cache_before=gh,cache_after=gh,
                              fork_after_sha=fp(k+'after'),prior=None)
                    if p0:
                        pp['prior']={q:pred[p0][q] for q in ('raw','token_ids','fork_after_sha')}|{'key':p0}
                    pred[k]=pp
    i={k:r[k] for k in ('id','domain','condition','root_sha')}|{'trials':t}
    p={k:r[k] for k in ('id','domain','condition')}|{'trials':pred,'checkpoint':{'toy':'only'}}
    return r,i,p

class Tests(unittest.TestCase):
    def test_native_full_parse(self):
        self.assertEqual(a.native(' YES.','A1'),('member',True))
        self.assertEqual(a.native(' ABSENT NONE','A2'),('location',None))
        self.assertEqual(a.native(' PRESENT R63\n','A2'),('location',63))
        for x in ('PRESENT R64','PRESENT NONE','ABSENT R20','PRESENT R01\nI think','prefix PRESENT R02'):
            self.assertIsNone(a.native(x,'A2'))
        p=native_response('YES','A1');self.assertEqual(a.check_native(p,'A1',None),('member',True))
        p['token_ids']=[401];p['stop']='horizon'
        with self.assertRaises(a.Invalid):a.check_native(p,'A1',None)

    def test_real_rf_sham_physical_and_overlap(self):
        r=fake_truth(); meta=a.wave_truth(r)
        pos=dict(layout='base',mode='A2',slot=0,family='main')
        answer=a.expected(r,pos,meta)
        self.assertTrue(a.decode_result(('location',8),answer)['correct'])
        self.assertFalse(a.decode_result(('location',7),answer)['correct'])
        self.assertTrue(a.decode_result(('location',8),a.expected(r,pos|{'family':'wrong_mother'},meta))['false_admit'])
        rev=dict(pos,mode='A3',slot=2,variant='positive')
        self.assertTrue(a.expected(r,rev,meta)[1])
        self.assertFalse(a.expected(r,rev|{'variant':'sham'},meta)[1])
        r['additions'][0]['code_sha']=r['refs'][0]['code_sha']
        with self.assertRaisesRegex(a.Invalid,'positive/sham'):a.wave_truth(r)

    def test_complete_text_fixture_and_injected_false(self):
        r,i,p=text_fixture()
        t,paired,nats,err=a.eval_root(r,i,p,{},p['checkpoint'])
        self.assertEqual(len(t),80)
        self.assertTrue(all(x['correct'] for x in t.values()))
        self.assertTrue(all(paired.values()))
        self.assertFalse(err)
        k='base:0:A1:2'; later='base:0:A3:2'
        p['trials'][k]['raw']='YES'
        p['trials'][later]['prior']['raw']='YES'
        t,_,nats,_=a.eval_root(r,i,p,{},p['checkpoint'])
        self.assertTrue(t[k]['false_admit'])
        self.assertFalse(t[later]['prior_eligible'])
        self.assertFalse(t[later]['correct'])
        self.assertTrue(t[later]['direct_correct'])
        p['trials'][later]['prior']['token_ids']=[321]
        with self.assertRaisesRegex(a.Invalid,'live fork'):a.eval_root(r,i,p,{},p['checkpoint'])

    def test_compiled_source_schema(self):
        q=dict(family='main',mode='CLASS',layout='move_early',wording=1,stem=1,slot=0,group='L3',
               prompt_sha=fp('q'),main_sha=fp('m'),ref_sha=None,append_sha=None,shape_sha=fp('shape'))
        z=e.normalized_trial(q,'wave')
        self.assertEqual(z['mode'],'class')
        self.assertEqual(z['runtime_layout'],3)
        a.check_trial(z,'wave')

    def test_intervals_and_no_power(self):
        self.assertAlmostEqual(a.cp95(0,32)[1],1-.025**(1/32))
        q=a.sign_pair([True,True,False],[False,True,False])
        self.assertEqual(q['after_only'],1)
        self.assertEqual(q['before_only'],0)
        self.assertEqual(q['roots'],3)
        self.assertIsNone(a.cp95(0,0))

    def test_seal_validation(self):
        with tempfile.TemporaryDirectory() as td:
            p=Path(td); b=b'{"ok":1}'
            (p/'f').write_bytes(b)
            self.assertEqual(a.source_bytes(p,'f',a.h(b)),b)
            with self.assertRaises(a.Invalid):a.source_bytes(p,'../f',a.h(b))
            with self.assertRaises(a.Invalid):a.source_bytes(p,'f',a.h(b+bytes(1)))

    def test_no_model_on_import(self):
        import sys
        self.assertNotIn('torch',sys.modules)
        self.assertEqual(n.VOCAB,a.VOCAB)

if __name__=='__main__':unittest.main()

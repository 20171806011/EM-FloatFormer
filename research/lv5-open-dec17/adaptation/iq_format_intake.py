#!/usr/bin/env python3
"""Synthetic-only FIT fixture, not the historical Pluto or CTTC readers."""
import argparse,json,shutil,tempfile
from pathlib import Path
import numpy as np
from scipy.io import savemat,loadmat
N=72
W={'old0':[0,16],'old1':[16,32],'p0':[32,48],'p1':[50,66],'new0':[68,69],'new1':[69,70]}
S={'old0':0,'old1':16,'p0':32,'seal':48,'reset':49,'p1':50,'query':67,'new0':68,'new1':69}
def fail(ok,label):
 if not ok:raise ValueError(label)
def synth(bits,flip):
 x=np.asarray([complex(1-2*int(a),1-2*int(b)) for a,b in bits],dtype=np.complex64)
 a=np.zeros(N,np.complex64)
 for name,(lo,hi) in W.items():
  z=(x[int(name[-1])] if name.startswith(('old','new')) else 1)
  a[lo:hi]=z*(-1 if flip and (name=='p1' or name.startswith('new')) else 1)
 return x,a
def make(p):
 p.mkdir(parents=True,exist_ok=True)
 bits=np.array([[[0,1],[1,0]],[[1,1],[0,1]]],dtype=np.uint8)
 bits.tofile(p/'source_bits.dat')
 m={'schema':'toy-intake-v1','provenance':'synthetic_only','clock':'synthetic_counter',
    'dtype':'<c8','array_order':'frames_concatenated','windows':W,'schedule':S,
    'independent_physical_witness':False,'qualification_both_pilots':True,'frames':[]}
 tx=[];rx=[]
 for i,z in enumerate(bits):
  x,y=synth(z,i==0);tx.append(x);rx.append(y)
  m['frames'].append(dict(id='toy-'+str(i),offset=i*N,counters=list(range(i*N,(i+1)*N)),
      paths=['toy0','toy1'],query=i,command_flip=i==0))
 savemat(p/'QPSKlink.mat',{'Tx_data':np.column_stack(tx),'Rx_data':np.column_stack(rx)},format='5')
 np.asarray(rx,dtype='<c8').tofile(p/'rx.dat')
 (p/'meta.json').write_text(json.dumps(m,indent=2)+'\n')
def check(p):
 m=json.loads((p/'meta.json').read_text())
 fail(m['schema']=='toy-intake-v1' and m['provenance']=='synthetic_only','contract')
 fail(m['dtype']=='<c8' and m['array_order']=='frames_concatenated','declared_endian_layout')
 fail(m['windows']==W and m['schedule']==S,'sample_offsets')
 F=m['frames'];n=len(F);fail(n>0 and len({f['id'] for f in F})==n,'duplicate_episode')
 raw=(p/'rx.dat').read_bytes();fail(len(raw)==n*N*8,'sample_bytes')
 r=np.frombuffer(raw,dtype='<c8').reshape(n,N)
 f=loadmat(p/'QPSKlink.mat')
 x,y=f.get('Tx_data'),f.get('Rx_data')
 fail(x is not None and y is not None and x.shape==(2,n) and y.shape==(N,n),'mat_shape')
 fail(np.iscomplexobj(x) and np.iscomplexobj(y),'mat_complex')
 fail(np.isfinite(r).all() and np.isfinite(x).all() and np.isfinite(y).all(),'nonfinite')
 b=np.fromfile(p/'source_bits.dat',dtype='u1')
 fail(b.size==n*4 and (b<=1).all(),'tx_bits')
 for i,(bits,row) in enumerate(zip(b.reshape(n,2,2),F)):
  fail(row['offset']==i*N and row['counters']==list(range(i*N,(i+1)*N)),'duplicate_or_missing_counter')
  fail(row['paths']==['toy0','toy1'] and row['query'] in (0,1),'route_placeholder')
  aa,bb=synth(bits,row['command_flip'])
  # Known toy truth checks shape-correct wrong offset / wrong actual byte order.
  fail(np.array_equal(x[:,i],aa),'tx_map')
  fail(np.array_equal(r[i],bb) and np.array_equal(y[:,i],bb),'fixture_waveform_mismatch')
  # Reuse the existing sentinel's separated policy view, not its physical diagnosis.
  from iq_sentinel import view
  arr=lambda z:[[float(a.real),float(a.imag)] for a in z]
  w={key:arr(r[i,lo:hi]) for key,(lo,hi) in W.items()}
  rec=dict(old=[w['old0'],w['old1']],new=[w['new0'],w['new1']],pilot=[w['p0'],w['p1']],query=row['query'])
  for arm in ('early','late'):
   pre,post=view(rec,arm,False),view(rec,arm,True)
   fail('index' not in pre and 'old' not in post and len(post['new'])==1 and
        int('pilot' in pre)+int('pilot' in post)==1,'cut_view')
 return {'toy_frames':n,'samples_per_frame':N,'physical_acceptance':False}
def tests(p):
 out={'good':check(p)}
 def bad(name,fn,wanted):
  with tempfile.TemporaryDirectory() as d:
   z=Path(d)/'fixture';shutil.copytree(p,z);fn(z)
   try:check(z)
   except ValueError as ex:fail(str(ex)==wanted,(name,str(ex)));out[name]=str(ex)
   else:raise AssertionError(name)
 def edit(z,fn):
  a=z/'meta.json';m=json.loads(a.read_text());fn(m);a.write_text(json.dumps(m))
 def raw(z,fn):
  a=z/'rx.dat';r=np.fromfile(a,dtype='<c8');fn(r).tofile(a)
 bad('wrong_endian_declared',lambda z:edit(z,lambda m:m.update(dtype='>c8')),'declared_endian_layout')
 bad('wrong_endian_bytes',lambda z:raw(z,lambda r:r.astype('>c8')),'fixture_waveform_mismatch')
 bad('nonfinite',lambda z:raw(z,lambda r:np.r_[np.complex64(np.nan),r[1:]]),'nonfinite')
 bad('bad_mat_shape',lambda z:savemat(z/'QPSKlink.mat',{'Tx_data':np.ones((2,2),complex),'Rx_data':np.zeros((2,N),complex)}),'mat_shape')
 bad('wrong_offset_declared',lambda z:edit(z,lambda m:m['windows'].update(p0=[31,47])),'sample_offsets')
 bad('wrong_offset_actual',lambda z:raw(z,lambda r:np.roll(r.reshape(-1,N),1,axis=1).flatten()),'fixture_waveform_mismatch')
 bad('duplicate_id',lambda z:edit(z,lambda m:m['frames'][1].update(id=m['frames'][0]['id'])),'duplicate_episode')
 bad('missing_bytes',lambda z:raw(z,lambda r:r[:-1]),'sample_bytes')
 bad('counter_gap',lambda z:edit(z,lambda m:m['frames'][0]['counters'].__setitem__(5,6)),'duplicate_or_missing_counter')
 bad('illegal_tx_bit',lambda z:(z/'source_bits.dat').write_bytes(bytes([2,1,1,0,1,1,0,1])),'tx_bits')
 return out
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['make','check','selftest']);ap.add_argument('path',type=Path)
 a=ap.parse_args()
 if a.mode=='make':make(a.path)
 else:print(json.dumps(check(a.path) if a.mode=='check' else tests(a.path),indent=2,sort_keys=True))


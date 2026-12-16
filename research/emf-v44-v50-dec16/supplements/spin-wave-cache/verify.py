import ast, hashlib, io, json, math, resource, statistics, struct, urllib.request, zipfile
resource.setrlimit(resource.RLIMIT_AS,(128*1024**2,128*1024**2))
base='https://raw.githubusercontent.com/jacobzohar/wave-based-neuromorphic-hardware/main/Demo/2_3_5_Robotic_output_classification_task/'
def fetch(path,size,sha):
 with urllib.request.urlopen(base+path,timeout=45) as f: b=f.read(size+1)
 assert len(b)==size and hashlib.sha1(b'blob '+str(size).encode()+b'\0'+b).hexdigest()==sha,path
 return b
fetch('train_test_svm.py',9809,'4d0dc6ab3448cec4bd0ac48cbbbf614782ab87cc')
xs=[tuple(map(float,r.split(','))) for r in fetch('data/Train2X.csv',150000,'030868cf0b1c64ef243b443dc0dcbd3b1f93bd1b').decode().splitlines()]
ys=[float(r) for r in fetch('data/Train2Y.csv',25000,'a5305dc5a0bee6c5c7b351f63c1c271c0b447601').decode().splitlines()]
idx={x:i for i,x in enumerate(xs)}
assert len(idx)==len(xs)==len(ys)==1000 and len(set(ys))==2
pairs=[];ties=0
for i,x in enumerate(xs):
 if x[0]==x[3]: ties+=1;continue
 z=list(x);z[0],z[3]=z[3],z[0]
 j=idx.get(tuple(z),-1)
 if j>i:assert ys[i]==ys[j];pairs.append((i,j))
assert len(pairs)==112 and ties==250
blob=fetch('data/swrc_features.npz',27793352,'6d35c30379394151edd4c8977a19bc899c277cbd')
with zipfile.ZipFile(io.BytesIO(blob)) as z:
 assert z.namelist()==['psi.npy']
 assert 30000000<z.getinfo('psi.npy').file_size<30001000
 with z.open('psi.npy') as f:
  assert f.read(8)==b'\x93NUMPY\x01\x00'
  n=int.from_bytes(f.read(2),'little');assert n<1000
  hdr=ast.literal_eval(f.read(n).decode())
  assert hdr=={'descr':'<f4','fortran_order':False,'shape':(3,1000,2500)},hdr
  rows=[f.read(10000) for _ in xs]
  # Consume rest to verify ZIP CRC without retaining other variants.
  while f.read(65536): pass
del blob
unpack=struct.Struct('<2500f').unpack
assert all(all(map(math.isfinite,unpack(r))) for r in rows)
def summary(ps):
 ds=[];cos=[];ab=[];exact=0
 for i,j in ps:
  x,y=map(unpack,(rows[i],rows[j]))
  d=[a-b for a,b in zip(x,y)]
  exact+=all(v==0 for v in d)
  ds.append(math.sqrt(math.fsum(t*t for t in d)/2500))
  ab.append(max(map(abs,d)))
  den=math.sqrt(math.fsum(a*a for a in x)*math.fsum(b*b for b in y))
  cos.append(math.fsum(a*b for a,b in zip(x,y))/den)
 def stats(x):return [min(x),statistics.median(x),max(x)]
 return dict(n=len(ps),byte_collisions=sum(rows[i]==rows[j] for i,j in ps),numeric_collisions=exact,rmse_min_median_max=stats(ds),linf_min_median_max=stats(ab),cosine_min_median_max=stats(cos))
out={}
for lab in set(ys):
 pp=[(i,j) for i,j in pairs if ys[i]==lab]
 pool=[i for i,v in enumerate(ys) if v==lab];left=set(pool);cc=[]
 for i in pool:
  if i not in left: continue
  js=[j for j in sorted(left) if j!=i and sorted(xs[i])!=sorted(xs[j])]
  if not js:continue
  j=js[0];left.remove(i);left.remove(j);cc.append((i,j))
 out[str(lab)]=dict(count_min_le_3=sum(min(x)<=3 for x,y in zip(xs,ys) if y==lab),swap=summary(pp),same_class_nonpermutation_greedy=summary(cc[:len(pp)]))
print(json.dumps(dict(strata=out, all_rows_distinct_bytes=len(set(rows)),ties=ties, peak_rss_linux_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),indent=2))


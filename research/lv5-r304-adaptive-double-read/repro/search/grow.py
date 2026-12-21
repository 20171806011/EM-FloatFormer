#!/usr/bin/env python3
from mixed_coeffs import *
import forest_coeffs as fc
import ast,sys,glob
from pathlib import Path
import mixed_coeffs as b
def remap(wit):
 if len(wit)==2:
  return [[[i if i<m else (i//m)*M+i%m,s] for i,s in group] for group in wit]
 return [[[(i//m)*M+i%m,j if j<m else (j//m)*M+j%m,s] for i,j,s in wit[0]]]
rows=[np.array(ast.literal_eval(t.split('ROWS ')[1])) for t in Path('guardfit.out').read_text().splitlines() if t.startswith("try ")]
knew=3
W=np.vstack((U,rows[knew]))
M=len(W)
assert M>m
A=[None,W,np.einsum('ai,bj->abij',W,W).reshape(M*M,-1)]
items=list(it.chain(it.product(T,F),it.combinations_with_replacement(T,2)))
old=[None]*len(items)
for p in glob.glob('mixed_?.jsonl'):
 for row in open(p):
  k,block=json.loads(row)
  old[k]=block
assert all(old)
arg=int(sys.argv[1])
if arg==2:
 fc.dump(np.rint(W*c.E).astype(np.int64).tolist(),'expanded.json')
else:
 file=Path('expanded_'+str(arg)+'.jsonl')
 done=set()
 if file.exists():done={json.loads(t)[0] for t in file.read_text().splitlines()}
 with file.open('a') as out:
  for k,(f,g) in enumerate(items):
   if k%2!=arg or k in done:continue
   C=combine(f,g)
   block=[remap(x) if x else [] for x in old[k]]+[[] for _ in range(M-m)]
   flags=[0,0,0,0]
   for i in range(M):
    if block[i]:continue
    Z=compute(C,W[i])
    wit,l,v=solve(A[f[0]],A[g[0]],Z)
    flags[l]+=1
    block[i]=wit
    if l==3:print('fail',k,i,v,flush=True)
   print(k,flags,flush=True)
   print(json.dumps([k,block],separators=(',',':')),file=out,flush=True)


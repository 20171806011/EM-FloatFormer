from scorer49 import *
def fixture(each):
 t=[];p=[]
 for c,r,h,j in product(CONDS,range(each),permutations(range(3),2),range(3)):
  b=CLS[h.index(j)] if j in h else 'ABSENT'
  u=f'{c}.{r}.{h}.{j}'
  t.append(dict(uid=u,condition=c,root=f'{c}.{r}',history=h,ref_symbol=j,answer=b))
  p.append(dict(uid=u,logits={'P':[1,-1,0],'Q':[-1,1,0],'ABSENT':[-1,-1,0]}[b]))
 return t,p
for stage,each in [('dev',2),('final',8)]:
 t,p=fixture(each);assert score(t,p,stage)['passed']
 # Ensure an individual condition cannot be ignored even if overall gates pass.
 for i in [0,18] if stage=='dev' else [0,18,36]:p[i]['logits']=[0,0,0]
 x=score(t,p,stage);assert not x['passed'] and x['classes']['ties']==(2 if stage=='dev' else 3)
 assert x['strict'] in (16,69)
 try:score(t,p[:-1],stage);assert False
 except ValueError as ex:assert 'bijection' in str(ex)
 t,p=fixture(each)
 # Perfect match/P discrimination, but cannot see Q: a true one-slot diagnostic.
 for h,v in zip(t,p):v['logits']=[1,-1,0] if h['answer']=='P' else [-1,-1,0]
 x=score(t,p,stage);assert not x['passed'] and x['strict']==0 and sum(x['classes'][f'{k}_correct'] for k in CLS)==(9*each*12)
print('virtual fixtures pass')

# B2995｜三列三目标分母八十一的严格区间核验

核对 [(6130)–(6131)](https://chatgpt.com/space/page_c4075755eac88191901bcfe1a09853af)。a=2、n=3、k=2，目标均匀，三个完全相同的单列为
```math
W=\frac1{81}\begin{pmatrix}
 18&18&45\\47&16&18\\16&47&18
 \end{pmatrix}.
\tag{6132}
```
所有行均严格为正，双向行比上界 47/16<3。取 M=9、η=1/243、c=10/81，A,B,C 依次为 47,16,18 除以 243。于是 u=(61−√1885)/54，按 [第 8862 节](https://chatgpt.com/space/page_035cab9ec8a08191987748c34071a805) 得 U,Vₜ,Mₜ。直接代入得 M₀(1,2)>0.00514、M₁(1,2)>0.03035、M₁(1,3)>0.03960，满足第 8863–8864 节的全部正格要求。本组使用显式不等式核查，故不依赖“充分大”的未指定阈值。
# 8869　有理区间证书与费用
接 [区间算术前缀](https://chatgpt.com/space/page_284986d828e0819192abc0b75930779f)。第 1427 次逐坐标检查边缘恒等式与严格梯度间隙。线性恒等式以解析配平为据，程序另作包含性检查。输出为整数上下端点乘 10⁻¹⁴，依次为 u,x,y、上述三格、S、Γ_X、Dfull。特别地，以 nat 计，
```math
\begin{split}
 0.35993745483400&<S<0.35993745483401,\\
 0.00489393236284&<\Gamma_X<0.00489393236285,\\
 0.74356876619694&<D_{\rm full}<0.74356876619695 .
 \end{split}
\tag{6133}
```
Dfull 取 H−S+Γ_X 的精确表达式。不能把给出的十进制端点直接当作临界预算，因为稍大的预算已有有限实现。
```python
from itertools import product
third=I('1/3');a=2;c=I('10/81')
A,B,C=[I(Q(j,243)) for j in (47,16,18)]
W=[[I(Q(j,81)) for j in row] for row in [(18,18,45),(47,16,18),(16,47,18)]]
u=(61-rt(1885))/54
x=(third-c)*u/(1-u);z=third*u;y=third-c-x
U=[[c,x,y],[x,c,y],[z,z,third-2*z]]
V=[[u,u,1-2*u],[3*c,3*x,3*y],[3*x,3*c,3*y]]
M1=[[c,2*B-x,2*C-y],[B,I(),I()],[C,I(),I()]]
f=[1,0,2];j3=range(3)
M2=[[M1[f[i]][f[j]] for j in j3] for i in j3]
M0=[[U[i][j]-M1[i][j]-M2[i][j] for j in j3] for i in j3]
M=[M0,M1,M2]
def cz(v):assert v.l<=0<=v.u and v.u-v.l<10**8
cz(y-z)
for t,i in product(j3,repeat=2):
 cz(sum(M[t][i])-third*W[t][i])
 cz(sum(M[t][h][i] for h in j3)+third*V[t][i]-2*third*W[t][i])
 active=[]
 for j in j3:
  k=M[t][i][j];r1=U[i][j]/V[t][j]
  if k>0:active.append(r1)
  else:cz(k)
 for j in j3:
  if M[t][i][j]>0:cz(U[i][j]/V[t][j]-active[0])
  else:assert U[i][j]/V[t][j]>active[0]
def info(row):return sum(z1*lg(3*z1) for z1 in row)
gamma=sum(w*lg(9*w) for row in U for w in row)+sum(third*info(row) for row in V)
S=sum(info(row) for row in W)
H=lg(3);Dfull=H-S+gamma
for q0 in (u,x,y,M0[0][1],M1[0][1],M1[0][2],S,gamma,Dfull):print(show(q0,14))
```

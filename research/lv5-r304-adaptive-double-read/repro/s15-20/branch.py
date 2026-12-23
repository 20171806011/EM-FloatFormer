"""R304. The 2-core has maximum degree 3 and no adjacent cubic vertices.
Python >=3.10, standard library only. Keep assertions enabled."""
import zlib,base64
from itertools import combinations,combinations_with_replacement as combi,product
from fractions import Fraction as F
import math
if not __debug__:raise RuntimeError("enable assertions")
q0,q1=map(F,('0.452635694306432','0.452635694308432'))
r0,r1=map(F,('0.283617917258245','0.283617917258445'))
c0,c1=map(F,('1.1303531785','1.1303531787'))
assert 1<c0<c1 and c0*c0 < 1+q0*q0+2*q0*r0*r0
assert c1*c1 > 1+q1*q1+2*q1*r1*r1
lower,upper=(q0,r0,c1),(q1,r1,c0)
units=10**12
def obs(T,s):
    return tuple(tuple(math.prod(T[j][a][u>>k&1] for k,j in enumerate(s))
                       for u in range(1<<len(s))) for a in (0,1))
def row(E,m,qr):
    q,r,c=qr
    return tuple(q**a*sum(t*r**(a^(m>>j&1)) for j,t in enumerate(E[a]))/c for a in (0,1))
recipes=[((),0,1),((0,),2,0),((0,),2,3),((2,),1,0),]
def basis(qr):
    T=[]
    for s,i,j in recipes:
        E=obs(T,s)
        A=row(E,i,qr),row(E,j,qr)
        T.extend([A,A[::-1]])
    # A four-cycle. The root depends on its prior and next neighbours
    # and an external input a. Other sites are AND of their two neighbours.
    q,r,c=qr
    H=[]
    for a in (0,1):
        h=[]
        for x in (0,1):
            val=0
            for y,z,w in product((0,1),repeat=3):
                f=216>>(w+2*y+4*a)&1
                b=(x^f)+(y^(x*z))+(z^(w*y))+(w^(z*x))
                val+=q**(x+y+z+w)*r**b/c**4
            h.append(val)
        H.append(tuple(h))
    T.extend([tuple(H),tuple(H[::-1])])
    # Three ANDs from a length-three path with the same parent at both ends.
    H=[]
    for x in (0,1):
        h=[]
        for y in (0,1):
            val=0
            for z,w in product((0,1),repeat=2):
                b=(y^(x*z))+(z^(w*y))+(w^(z*x))
                val+=q**(y+z+w)*r**b/c**3
            h.append(val)
        H.append(tuple(h))
    T.extend([tuple(H),tuple(H[::-1])])
    return T
lo,hi=basis(lower),basis(upper)
for i,H in enumerate(hi):
    for a,u in enumerate(H):
        if i in (2,3,4,5,8,9) and a==i%2:continue # P/P or A/P^2
        assert sum(u)<1

import json,hashlib,sys,math
from itertools import product,combinations,combinations_with_replacement as combi
from functools import lru_cache
if not __debug__:raise RuntimeError("enable assertions")
def bit(m,i):return m>>i&1
def truth(m,y):
    return bit(m,sum(b<<i for i,b in enumerate(y)))
@lru_cache(None)
def gates(d):
    if d==0:return (0,1)
    vals=range(1<<d)
    S={0,(1<<(1<<d))-1}
    for j in range(d):
        t=sum(bit(x,j)<<x for x in vals)
        S.update((t,((1<<(1<<d))-1)^t))
    ms={sum(bit(f if not bit(x,j) else g,x)<<x for x in vals)
        for f,g in product(S,repeat=2) for j in range(d)}
    return tuple(m for m in sorted(ms) if all(any(bit(m,x)!=bit(m,x^(1<<j))
                 for x in vals) for j in range(d)))
assert list(map(lambda d:len(gates(d)),range(4)))==[2,2,10,24]
@lru_cache(None)
def kernel(d,s,m,up=True):
    if not s and d==1:return (hi if up else lo)[m]
    q,r,c=upper if up else lower
    E=obs(hi if up else lo,s)
    return tuple(tuple(q**b*sum(t*r**(b^bit(m,y+(u<<d))) for u,t in enumerate(E[b]))/c
                 for b in (0,1)) for y in range(1<<d))
def copies(d,s,m):
    return tuple(math.ceil(units*v) for z in kernel(d,s,m) for v in z)
def rule_masks(js):
    return [(I,m) for e in range(min(len(js),2)+1) for I in combinations(js,e) for m in gates(e)]
@lru_cache(None)
def constraints(cols,h,allow):
    q,r,c=lower
    t=len(cols)
    rows=set()
    for s in range(0 if allow else 1,1<<t):
        if s and not s&((1<<h)-1):continue
        drop=[i for i in range(t) if bit(s,i)]
        keep=[i for i in range(t) if i not in drop]
        L=[[(-1,b) for b in (0,1)]+[(j,b) for j in keep if cols[i]==cols[j] for b in (0,1)] for i in drop]
        live=[i for i in keep if i<h]
        opts=[rule_masks([j for j in keep if cols[i]!=cols[j]]) for i in live]
        for sub in product(*L):
            if any(j>=0 for j,b in sub):continue
            zs=[]
            for a in range(1<<t):
                z=[bit(a,i) for i in range(t)]
                if any(z[i]!=(b^(0 if j<0 else z[j])) for i,(j,b) in zip(drop,sub)):continue
                bonus=math.prod(upper[2]/upper[0]**z[i] for i in drop if i>=h)
                zs.append((a,z,bonus))
            for choices in product(*opts):
                out=[0]*(1<<t)
                for a,z,b in zs:
                    for i,(J,m) in zip(live,choices):
                        b*=q**z[i]*r**(z[i]^truth(m,[z[j] for j in J]))/c
                    out[a]=int(units*b)
                rows.add(tuple(out))
    return sorted(rows)
def plain(i):return not i[1] and (i[0]==2 or i[2]<2)
def singles():
    for j in range(2,12):
        yield (1,(),j),copies(1,(),j),((0,1),1,True)
    for j in range(12):
        for m in gates(3):
            yield (2,(j,),m),copies(2,(j,),m),((0,1,1),1,True)

def check_cost(A,w,target):
    # removed rows leave R(z)<=1; pay every unmet coordinate individually
    den=10**10
    assert all(type(i)==type(t)==int and 0<=i<len(A) and t>0 for i,t in w)
    extra=sum(max(0,h*den-sum(t*A[i][j] for i,t in w)) for j,h in enumerate(target))
    cost=units*sum(t for i,t in w)+extra
    assert cost<units*den
    return F(cost,units*den)

data=(
    b'eNq1XVG2LCmqnVB+CCrKWGrVDHq9v57/2xiaKWpFnKzTt7r7I/uEaGwQNohRf/3ff//zn9dff4VXZM1cS6l/v/7il1AoWVUTfsmL'
    b'KOZCzDHgZ32VypJLLBz+xm88TRJiDkRZ2+Ocg1KoNdf2ONWSKUssET/1FXOOiWNMsY2mF3PKVDSytKmp1pqkSX/9FV8SpZQYamqy'
    b'IDoV0qA6BoeMebCePjhUUZVaUhsM0cSZIl8LjyVkzSVRwej+5vyKNaoSB26LL6o1aSiVrsXj3VMVTtoWnzAXftX39IzXioFqn56V'
    b'Y1U8dE0fWKvGlK/FR0wSNUnObXR4VQirpLGN1RQyR2mgAXLMUUIEsBfkUlLVQEH6xJEBilQJp9fOWBZGarnGjje61JUcpPlFiW3V'
    b'whk/KeAVE15emi6J3cMEdaQURAK3NQdvGQy4DA4VIGQLwd8D9JUoJG5zVydO7+em/+3c9KqqIcdSbbLyYqXMhQtdUxPUmGNNDULO'
    b'XjqkMZOWLHikSSuvy8IllD6ese4c29I5+j3AafmdX4kT3is0o4umQLO4lK+1m+FmxupZY9cZDIVZmC+Vui2DyQt0nYAlHXAz4QQD'
    b'rrHZkr2K30Re+G4Bbvj6KobzvL8j7Rt8xj3e416ecI9f4b74Ioh3uNMPcJ+RritSC+4OqWXv7LjXW9wXaeurbLjzjjsccoI4iSd5'
    b'+SXZXBvUIX15MSmcEVE6jV/toDyNxwKhNQ3NNT45HezSnBFxiK+9HLHXK9vb7rKenMiDrEWn4iIfhs+hb9EhjP/BPDdpkXOBjUQ+'
    b'DD/pNMPJa6zER52mV1YmSIzaYOScFHPJFbqSLTtwC4WKIBARFGDrNhNt2qolJMoxsguF0+J3L+OQ8V6G5QkZfkBm3birOI/M5mXY'
    b'vb3HSV+YtOYibdf/DItgQbRZfwuwjh3FRY35Be+Gfyweb1uhLfYD1d+rbLmXXR5k8yLbb7TNHAk8AiBLDgfrDosS4AESRgMt1Wtu'
    b'gTSB85aDSv223Oai381FztbJYIAxSKHYpReugTkU6fEVwT9i/rGx7lYeYUwMO4U7vTAzvoQHhqHCiiqcSv1ZZJ/e41KI85s7SgiA'
    b'BVFHutf3m45djLBtILD4EIvUk3RxMEB6TRWIlStYemGnSL4yplvM2WNeHjBfUV5WeovyHsc3lH2e4CPxAeU58rIHfUfZv+ku3aHs'
    b'hZ98/IoyWK0mZCGp8dKZ5baVl5QlUPNknL+TFu+llSdpMK8aJHSvarsqZhGJPdJaUFVEW6kXjBag4bhiD7wgOzYWCVPnO7MwvRdG'
    b'D8LSto8+K99VegjciADIzJCRSWeCYrwQauWDyo3qIZoVKDr8LJDPj+/SPeXOq5Zudi3SIMd3tjyInvKgto25ZqHcIuXtSh64VL3X'
    b'wprby4MWeMVJHrTwRBqcFjbpnoDrrRboj2rhYSUPWgBHEMKOF+lbCauG7wJNODGKtLEXRiYRQsgtjYnGpISA+8iJyHhXFpCr7se/'
    b'mU02PuNno4fZLMAJyE68dJxfFT6kIMT0MkkkzVladaZRDhiUpVk0UpZprClp1JboAhKLChnk6k0LZnnVD1c39TYZfTsZ8mJOEQT2'
    b'zTNg5YiBuVmEGdyUKBuvmMUZD4T7tD/n+GGtCW5SYUbavGb11bFmSFOd6Nqen/qY4YVgb06Z3gnr2F5/b9IF65fKMb/hMBPtTNOL'
    b'gs1VQjaJ3VJ7DSIVMyEK+SdYsMei/BAL9/bVLf6AxbzgK358oNmx4Pntd9kzFl40dsQTFgR+T3BaV52qRMIDMmhSKSrYb50NfCMq'
    b'3okqD6KQUVWYdtDm72CNMSQRuCUd0TtnbIg0LAk0L5ZKrQRp0ZsstoeSSve8szR9kEYP0tLBzq3yGuFqDsqENc51m5ZSWVJVtXaX'
    b'9HG/m6otLoBDCRyaiWInCroFnoh3iGfdVa8zzWx+nSg5QzGqV0CCaJSHbjaYxSOxKjxdXNxXphCN3LI25VqsQ6hs1otFRCTPJedL'
    b'0UaDkauOAI8ZzPk3H4jXq5LsN8jyiKi3mlg8TsPrRhO8ACQ/10T6ShPrRNWhq7eaoD+lieo0od9pomVjsWLhvbYI8pE09CrpBtX0'
    b'M7+KaMlVk/YKAwF1qdifV4RGUg//KzIKsj+eyGsbLsdPRPcTIYYgG9AkypcHQnIakYRFGT7DkjYYVi/czU9TdCpctfI+V4K1dv3P'
    b'o/VhLvrVXFYfL3DRVa78jwhOuSYeaobjA2Ptpx55M2O4ygoCHrSrXbPCq/KorgdERamtVmRbBLJBbrT2LNsSRUjXXtycf5reKSUI'
    b'f9fGwUFB9iUfnFVdqMTCh2k5qIN65ohp75EC4hQ2ZTlIb4jDsKxst48+sAvEONDj62mjmO9Mcwc83gNeHgCPvwBcPOD0BPhymrkg'
    b'tALuKAl7/HfA6y3gXtqBwjjAeQMcgsDnahedpIDacStokt/1RmlqJOMpEscxR5agtdRnWd5VGae5lWU1hCxZQ+RxKBGwzakMFgKy'
    b'T6K59gOQmBKZX+/njZFTAgmNHN658EeaPkijB2mLtvdMpwmruaSDeg8Mx1vtLs4IGICq/4bUzGWdTfl+J68R3EwcFl7zIWnYQmcF'
    b'A89AMfFZmzlatUGvQgaBI2IAd0Zuh/zYjKNyiRUooqV0lww2CYPWVOoxD9x8mwN/bUKQB/D5G/DTV+Cvrm7JUtYtPoNPvwK/zuDr'
    b'Lfj0CP60ZpAAezj0rogEOhRZx96vBU7oAv2J00zL78dFH1HOKMs84/0kG59ZJtn8C2dzSNfhs+Gv4J/UmRO7h3cauVYT8Ffo78re'
    b'TB3gXKGCxNazM7qbmv6nU/tcfs1fkUK34/UUflDV+Mu2w0SXrmqVBEzAHPqIUox/xpExzFVli6HtwD9rOpUw9nQlYzchnIwatMMF'
    b'GhI7eMsqPyiPHPQ7jb5ql5/3ahsKcyPkll4yBmzRaiAw0R3WeAtr+RrWcg8rPcJ6X2tZYZ2QWAx/h7XewuqFXYX4G1h5h3Uukazi'
    b'8isTYT546C4uEggG/LecKiyrksvT8KeqShTVYhlxZ70BjtWy1n9VVHHC6EHYotE1bs98b9GgFZjvre8ujV8GnxSKRB30M4kcFQrP'
    b'j7ik1np3HVlxVIWbvlgUq2mjylXQBe9H4lYv506bssjQwf9HFyXzslZd1yddL7F49TwOUe95rIj+sJ9vEfVbfRfmEd08DzvUPL6w'
    b'sgCjYmsJ/RGI6kGkL0HEq4Hel37YML+1nTw4y8mg1ODUVmHYZfXmLwRF0PIad9lyK7s8yOZVtqcCGwsGv0SiABZ02E5h0Z+tG8pH'
    b'MKdxzF5N2fVYmHYRbJ2JfjVTaw9oHWJxOGakwrAcKsfEbo0wN+sG7VOMQwZ6dRQvJ04558Cil+uKy6rTxhg+b9FVMZnchtCXdQuy'
    b'kyu1HP8gXLYjxUxsJ3d6rGKsnk5yso0o9BO4t9z3Hu4V4WWhtwjLRh42hCdMqw/3XxcqFoTZLXUT7hDeyhaPCEtGnkXtmMlOVbUo'
    b'1TT6CqOy4td1CpG/EhbvhZUHYa0PA/q78hXrw+AqoZcSYAlSMuhfDN1Go3Xe4L+5lxYiVTD2RPnTh/EWpvfC6EFYWvePgprFEga3'
    b'W+sSa+xByhSE8LLn9HUxS9dCxhtVmBMTawhf49xdquzZe3Y50P3OtYRpTq+2jInWjMkr17xyNJbaiobrIVAiRUyMIb1rBXYxQBP/'
    b'oAi1qmOvVNyqYy3lyFfqSF+pY53Ls369VQf9QXWsJ0HfqQM+JFlPkyYaLbQIcPU619xYRdoYTLULIyVl/kFBPn41l2yMxs31WIu2'
    b'2ypWWK2dVsP3w2cMD4+kg2FnqRPl+WE2qsvINBCbxtEVok2yho/LBOFbCiBMb/L5kV2dqG0m+s1M8HRFrBVF0yiPMVhxr3EbV4LH'
    b'hNemwS5n2dF2mlqv67s/ILdLDyVdVRBG/Cr9YtCVw9oNn9xLftO6oCm/6jT/7uBbUmu9cUdIIJiwHYb/frdgjW4ykFaJgd91vAh/'
    b'EFM8CRf3FtZ/FbDfOWnYZdlCx/2qAQnor0J++AnA7AEujwAjK8nwZ8SbCf4GbjnAPQFcHT4nuCdI5jbEcoTbm8km3MHtZdtCn+AW'
    b'uEVLzS42g6XE3qbVKkZgG9wPeMycvxAW74WVB2FguoI8S65dmwGBWHlo+FS2MzSGj5bRVap20S33g5IkxWrlMY+j+lmY3gujB2Fp'
    b'20z/1FXaO6j9xTu7pSBwSCno6Pv8HALt6m6FsU/Fhpd7fMZXhSre54rHFkKX6VzlbJstOYMBzhio2BflcS9bDAULYIA1jgP80sgv'
    b'bVOxGboi1wytm98UbvlwKVcbMfZlDKXUHi7s1gbCaMtrWqdvtCPU1O8R1XudLA7OAtutTnhFSb7SSfpOJ9ts1eGstzqhP6mT6nSi'
    b'3+mkvFICzyiXKMMMa8Q+enONBTP/G84mxgLOdl0FaNzvk4KAbKg1egv3qz3xq8kW/ZszcpPR/WQW/9i4YBjHiAUYWd193NHLiFic'
    b'e7l3fpii0+amn/qpbA9bmIfr/Vz0u7m226/ZLgLgib6nSkHw7NyxlUy8UR9uvypSyCxjPB6I1n7U9wzIusJgKIz6QcrWBxbed2am'
    b'39C/1SvNNKn3AFdLQuW6kLX6sbowGvA40G0gk+rOAZuKPiG19T1gIjCB9z0Ct8cAOkENiAe0jz4wHPgWKCX07uWrSRyUGv873329'
    b'Q708oR5/hbosqNMz6jPOdQVqRX1mLp7y76jXW9S9sAPR8ajzjjohOoiduR/EWQsVRmdF9jNu+2DjRey2cBq+2EB5Gm6UEGkFJ3ft'
    b'NZ+vvaYqloGMFBlirRUQPmATVZ0o/VbUos0tZSswPeJQD+o70Jzt1usizW7W4RE5saSTPsHNaztFO+oT285ufPN1iyTDmLC6MM7u'
    b'E1mlHcKvJslEsMmoPLotva6Q6rPl6HW+9eozzNW7OGSWDFOekOEHZBwSJ+7ikNn8C7u39zhZSEeCC2Ycf4yFxVb8U66qpFv7Fmjz'
    b'S+w+oLAW3jbC1d0cNLUG1nHr9SNb7mWXB9m8yE6voqSQXendG5pioJFHJdAqKe9rIfPDFkkJ/+k3cSySzh/xaHUrrgEGN3SSbZ9J'
    b'0FFxm6Xp/dT0P50aHtw+7KHXHWrE9BgRUSqNtqIMhEEZqR9l+4+TWGpUEyCFBfSYDsOM+v6wglXArBP7ii3WewBbLbmHlmoXWaxB'
    b'twf0+bcFdKys5KydY0EQgiDS+xFasLsU3KR3MjJIbc0lSF85QljJAK4eMDN3jL0vV3361IUxy951P4+2DTi+yTKcebFksdQyrplT'
    b'bLWET+/oBHm8h7w8QR7/PeSyQE6PkDuQ64rSAvmM0rJhTh0ad5B7Yeb9byHnHXLjOLFef1/FwQshZ8IuKe/G1mBFpGSNlYfhiwGU'
    b'p+GI4MaKcsjaI3gwPgcu875Qi+eRkna2mexIjUtPmyKCd4Ane5+8zML0QRjdC1s0asWCiHBv3ybq5d92Pk1xV6GF5HvL3KTNyeI6'
    b'/KTTFJBsxqtJZ9dpQiwokns5CRFdA4kVo3tEhzBM2CvuCYjAukbtftEXgh9QoxBdRJ8Wv7sXh4x3LxaC75HhB2QcEgdxHpnNwbB7'
    b'e4+TWr8hI4Og+mMsEDMUIV6uk1y3dou6To35ZXwBdIPebOazGdpiCyd4KKvQ/r3KlnvZ5UE2L7J9RN/MEf4CBCKpHiI6h0UJ2Ehi'
    b'tco06iKAEzROazlo1MfzbSr61VTUbu0EML4ySuBSEd9lfFNlrsJYnQR0DjnT+1T4buHxFWMSts6g6ysWeDhRGK8RYTuw+dxP9P2y'
    b'V7PN02uMqsjHa+4QrT0TbsOxCw+Ny+E1QO1yPgi3Q0aqlGIZkQkblfP1lbRF1iF+I9/Gn8eHGx7wZo93ecB7RXhZ6C3Ci4u0r2Us'
    b'CM+YVh+Ad4RdwGUP+I4wu6Vuwh3CXvbBtW8ICxySiI6eiWLfm8vvr5tAjkHe76t+IyzeCysPwq6MV5X7fbEc7DIZj2s+VjoRkOnR'
    b'nQvuBfjDSJ8ReMmKZ/F9yjAJ03th9CAsrfsHq1b7WEA+aPMQq+1cVzKy0M78kCRKqsw5HLTdjulTtstpnVeusdslGZZ0LNOBgRbM'
    b'ldNxNs+3s8to7nfvdVD/SZa2/Ie2/MdruJ3uIGCk2L9kgd2H/Ch1fReYEXLK94UZqCciHX7fIQafgjSmQxq36mRxaaew7nTCK0ry'
    b'lU7SdzrZZvOEXG91Qn9SJ9XpRL/USbFtJtal1r13liD21Qw+MYy0sRk7JCj23bhBQoERPP/11a/4qvbJLyuBjvaJLyaTjd74yeh+'
    b'shbyEFg0h3HKAFn1qo0YMJrhQICkvnOW99OmIqhPrD//H0v/wVLHt2nPw/VhMvrdZFbxtuszotc5g4TQPl4yvvmGsTnyuMx6qJ4R'
    b'fo+yTmlfOjFL/+SVEKfXnhGx7xeAnseuoQgnS3Czw23Ov9smUbVTo54gI+eArmOmfzhjmD7s2kwViXmwjt7RSDV92tXyPhB6CtdV'
    b'7VbvribbSrfHUwa4mtwk7qPt7tL8Ddp2RxzrxpuW8cUU/xHaGfF4i3h5Qjz+AnFZEKdHxGeMtyOBFfEZo9ZYOClgR7zeIu6lsdwj'
    b'zhvi7oAg2FXOBGcxNhDDN0Yp47gBkGAliUbHjfXtR6y8/kAYe2HlQVhyccWqFWRnhGF8soZTrGSfWx3ViopnkYaN3s7cjh9hT+9m'
    b'wo80fZBGD9IWfSMiltYJMxoVS07mZ+Sg3vMJxGy3q7T2nZ7+1am9rQJBCAld1FDOR/gMU6lICvSk/WQVAYBe25YyXql2unzdL9Fo'
    b'uf0oNGix28lhkPRpGNtlg4DM/boTZdV5xZ6tiMPxrFi8HtiIXicgCCQ1Rh53R4yc5FTS2BrV6sTvpjcl5IEZLmJc55ig2h2d08Pi'
    b'587nHbMe+As9pO/0sPo9nsGuDl2dlbLogX6lhzrrQW/1QA96aJ/1wga6ynszbocGCrfI/CqFkX4UTnWcC2gs/ZqGuV1r34ar3ueR'
    b'23nEz1Nu5+FlHtujgRJ4ULhKpQp3ixQ3n3Y72aVfQVY77i7MQ7kVXYqVlkLPoBhLAodFSnuyYTda3cTbXPTtXHZObofuLO8P16qV'
    b'YsvoqYYJW+V9uHsnrhmxJYP23bndbO3MJghsPIzyhHUESD/Pl8jW5URlKMstNM2/ewf7FNTqQlFap2JC9hzi++Nf887fGkM5cWnf'
    b'VogH6aunY2vjJBlsaOkL3aIr26ceieQnALMHuDwDbM2YCFpltbvfoC072svX/R0/OaC99oVO4O9oL85tke3Q3tpCn9CmEmD8qZWS'
    b'QCgASU7jsNs6cgGCDj/zhah4J6o8iEouo81zQtu/PAuHDGZK40CKLZ+9jr2NathhMLK1MNpLZmn6II0epKV9J8GDMEy2hIMyT2SF'
    b'2plPL32T3aEJ1oF80HW7slHtWxHh33EXSmCIoTferFOtHaFzbne/iy0RrKDudlJxbj50C9sUbGejppFeqiHQ2qhXtcRuBiI6U31/'
    b'06Uka9qtvUfX/t0AbO7h/dXOW3Ws/1IOeVAHLxjJF+pI36ljnWptBr1TB/05dVSnDv1OHUjxxZzAuGUOZkWYufysEbTAIaj1y3aq'
    b'PUFvCSMCOdyojva3n8+0d4H6meifZ/r7/wFSewk3'
)
def local():
    raw=zlib.decompress(base64.b64decode(data))
    assert len(raw)==26388
    assert hashlib.sha256(raw).hexdigest()=='2cfab942fe39ba77483188fb993d8c181253ed2bc3bd7ff85588d7e947632895'
    cert=json.loads(raw)
    keep=[];cost=[];a=0
    for (tag,t,args),w in zip(singles(),cert,strict=True):
        if w is None:keep.append(tag);continue
        cost.append(check_cost(constraints(*args),w,t))
        a+=len(w)
    assert len(cert)==298 and len(cost)==288 and a==1711
    assert max(cost)<F(999435,10**6)
    print('total, reduced, multipliers, max',len(cert),len(cost),a,float(max(cost)),flush=True)
    return keep
D=10**9;I=range(4)
packed=[
    (569947435,462853182,-103069005,-24132797,1442412304,136276526,31908077,433735220,121367644,115396694),
    (855482689,403284783,55536993,171087617,2032136660,-83089013,-496721630,55386700,136098809,585660496),
    (1076845057,902256878,-255042534,-111815949,1057547598,-47746891,-92029237,443227579,180324403,353524591),
    (913661123,213275280,-69915136,121895427,933552511,90791174,-158292318,282232711,106379990,626253547),
    (251035209,251073290,-3508064,5445306,884891398,-4582606,7113237,499425344,246785825,352073092),
    (901792837,736537480,-28195,49444921,1533282630,244063,-428014131,113571269,113489763,543294652),
    (730449567,165204221,-138485319,154407720,1330373992,207776207,-231665355,440430391,68980029,450155489),
    (780833238,231016771,-87175583,116326468,257729854,5311659,61204011,420988677,336671481,639875250),
    (257088577,314732431,-12344067,-57757150,1170945143,59315492,-173452123,405887541,168063649,315688950),
    (919804210,244698844,-80699320,78694140,252009519,14272117,-13917490,298977265,219638248,576744148),
    (530047821,530047821,-29149081,-29149081,530047821,-29149081,-29149081,338264321,338264321,338264321),
    (119340246,420778232,16412349,4654836,1483609486,57867815,16412349,476295042,135085808,38312755),
    (842730142,239013368,68508364,241551610,67788474,19430200,68508364,30648614,108063040,381016267),
    (1134953078,1134953078,-325681526,-325681526,1134953078,-325681526,-325681526,514304725,514304725,514304725),
    (824281167,897423890,-29763832,-11659013,977056943,-32404930,-12693577,240046316,94030334,36833324),
    (801825096,801825096,23146161,23146161,801825096,23146161,23146161,149235120,149235120,149235120),
    (876190501,367039771,46647964,155367883,153754456,19541022,65084239,39444453,131375533,437565472),
    (953270377,953270377,-138517712,-138517712,953270377,-138517712,-138517712,319678632,319678632,319678632),
    (821406062,600363798,23825130,79307309,1187603319,58806950,-69153535,152303793,113674236,244789849),
    (874542851,773861847,-49205755,-39296638,1341236618,-52777812,-249996279,251398800,158535493,372571492),
    (845430426,590555921,6407218,74502778,1178588709,52837123,-87362784,167530221,116925479,296072778),
    (857231228,733304465,-27306663,-25258526,1233292009,-22724453,-204573977,224631979,155515451,355474696),
    (827412966,626926066,3392124,42949076,1076282373,43663569,12307228,170376076,124433710,293223094),
    (846058988,729289180,-22907650,-32004839,1273875421,8756143,-73602334,201612165,129715079,262663275),
    (960776039,279578471,-91785605,40334577,335777433,-29927195,4386207,272628095,198588310,523955720),
    (870208932,357383295,-48665986,92393369,423862700,-14837856,44484057,289937135,218127865,516227517),
]
def gram(f):
    G=[[0]*4 for _ in I];it=iter(packed[f])
    for i in I:
        for j in range(i,4):
            G[i][j]=G[j][i]=next(it)+40*int(i==j)
    return G

P=[gram(f)for f in range(26)]
def transpose(A):return list(zip(*A))
def pos(A):
    # Fraction-free elimination, no division required.
    while A:
        assert A[0][0]>0
        A=[[A[0][0]*r[j]-r[0]*A[0][j]for j in range(1,len(A))] for r in A[1:]]

def mul(A,B):
    C=transpose(B)
    return [[sum(x*y for x,y in zip(u,v))for v in C]for u in A]

def tags(d,keep):
    out=[]
    for e in range(1,d+1):
        options=[((),j)for j in ((0,1)if e==1 else gates(e))]
        options.extend((s,m)for a,s,m in keep if a==e)
        for J in combinations(range(d),e):
            out.extend((J,s,m)for s,m in options)
    return out
def tables(d,keep):
    result={}
    for J,s,m in tags(d,keep):
        K=kernel(len(J),s,m)
        key=tuple(tuple(math.ceil(D*x)for x in K[sum(bit(u,t)<<j for j,t in enumerate(J))])for u in range(1<<d))
        assert key not in result
        result[key]=J
    return result
def edge(T):
    return [[T[(i&1)+2*(j&1)][i>>1] if i>>1==j>>1 else 0 for j in I]for i in I]
def vertex(m):
    return [[m[(i>>1)+2*(j>>1)+4*(k>>1)][i&1] if i&1==j&1==k&1 else 0
             for j,k in product(I,repeat=2)]for i in I]
def rot(m):
    return tuple(m[(u>>2)+2*(u&3)]for u in range(8))
def edge_test(keep):
    H=tables(2,keep)
    labels=[1,2,4,6,7,8,9,11,13,14,3,5,10,12]
    W=[[math.ceil(D*upper[0]**x*upper[1]**(x^t)/upper[2])for t in range(2)]for x in range(2)]
    B=[tuple(tuple(W[x][bit(m,u)]for x in range(2))for u in range(4)) for m in labels]
    for h in [2,7]:
        for j in range(2):
            B.append(tuple(tuple(math.ceil(D*x)for x in hi[h][bit(u,j)])for u in range(4)))
    for h in [0,7,8,2]:
        for m in ([46,78]if h==2 else [184,216]):
            B.append(tuple(tuple(math.ceil(D*x)for x in row)for row in kernel(2,(h,),m)))
    assert len(B)==len(H)==26 and set(B)==set(H)
    for i,T in enumerate(B):
        j=B.index((T[0],T[2],T[1],T[3]))
        A=edge(T);C=edge(B[j])
        assert C==[list(r)for r in transpose(A)]
        pos([u+v for u,v in zip(P[i],A)]+[u+v for u,v in zip(C,P[j])])
    count=0;s=(0,2,1,3)
    for i,j in product(range(26),repeat=2):
        if H[B[i]]==H[B[j]] and len(H[B[i]])==1:continue
        count+=1
        T=[[P[j][s[u]][s[v]]for v in I]for u in I]
        R=mul(mul(P[i],T),P[i])
        pos([[D**2*P[i][u][v]-R[u][v]for v in I]for u in I])
    assert count==644
    print('block Gram, transitions',len(B),count,flush=True)
@lru_cache(None)
def outer(g,h):
    return [[P[g][j][l]*P[h][k][s]for l,s in product(I,repeat=2)]for j,k in product(I,repeat=2)]
@lru_cache(None)
def left(m,g,h):
    T=vertex(m)
    return mul(mul(T,outer(g,h)),transpose(T))
def val(m,f,g,h):
    R=mul(left(m,g,h),P[f])
    return sum(R[i][j]*R[j][i]for i,j in product(I,repeat=2))

def main():
    keep=local()
    edge_test(keep)
    M=tables(3,keep)
    assert len(M)==90 and {rot(m)for m in M}==set(M)
    assert all(rot(rot(rot(m)))==m for m in M)
    seen=peak=0
    for f,g,h in combi(range(26),3):
        for i,m in enumerate(M):
            y=[val(m,f,g,h),val(rot(m),g,h,f),val(rot(rot(m)),h,f,g)]
            s=2*sum(y)+max(y)
            if s>peak:peak=s;arg=(f,g,h,i,m)
            seen+=1
    den=7*D**10
    assert seen==294840 and peak*10**6<999300*den
    print('local cases',seen)
    print('arg',arg)
    print('peak',peak,den,peak/den)
if __name__=='__main__':main()

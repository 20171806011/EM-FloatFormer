"""Render the two R304 Supplement 87 cost curves to stdout as SVG.
Usage from the research directory:
    python3 -B repro/s87/plot.py > repro/s87/tradeoff.svg
The plot uses rounded parameters. Run cap.py for certified intervals.
"""
from math import log
from xml.sax.saxutils import escape
import sys

q = 0.452635694307432017
r = 0.283617917258344563
rho = 1-0.204069497127374334
a = -log(q)
S = -log(q*r)
P = 1+q*q+2*q*r*r
unit = rho/(2*S)
ceiling = 100*rho*(q*q-q*r*r)/P/2
p0 = 1-1/P
pc = 0.297380677259565
hard = 2*ceiling*p0
soft = 2*ceiling*pc


def f(x):
    return log(P)+2*a*x+x*log(x)+(1-x)*log(1-x)


def costs(gain):
    x = gain/(2*ceiling)
    u = x*f(p0)/p0 if x<p0 else f(x)
    v = (x/pc)**2*f(pc) if x<pc else f(x)
    return unit*u,unit*v


def gap(gain):
    u,v = costs(gain)
    return 1000*(u-v)


def render():
    assert 2.28093<hard<2.28094 and 3.12090<soft<3.12091
    assert abs(costs(ceiling)[0]-.066802175409694)<1e-13
    assert abs(gap(2)-2.64678462)<1e-7
    assert all(gap(ceiling*i/1000)>=-1e-11 for i in range(1001))
    ink,mid,grid = '#172f40','#465e70','#d9e3e7'
    blue,orange,plum = '#006a93','#bb4b0e','#704488'
    s = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="486" '
         'viewBox="0 0 1000 486" role="img" aria-labelledby="title desc">',
         '<title id="title">同一档案上的换址收益与复用代价</title>',
         '<desc id="desc">横轴为换址节省的误码率百分点。'
         '逐索引上限与平均上限的最优额外遗憾系数在 3.12091 个百分点后重合。'
         '右图显示两条曲线的差，乘以一千。</desc>',
         '<rect width="1000" height="486" fill="#ffffff"/>',
         '<g font-family="Noto Sans CJK SC,Microsoft YaHei,PingFang SC,sans-serif">']
    def text(x,y,t,size=14,color=mid,anchor='start',weight=400):
        s.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-size="{size}" '
                 f'text-anchor="{anchor}" font-weight="{weight}">{escape(str(t))}</text>')
    def line(x,y,u,v,color=grid,w=1,dash='none'):
        s.append(f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" fill="none" '
                 f'stroke="{color}" stroke-width="{w}" stroke-dasharray="{dash}"/>')
    def dot(x,y,color):
        s.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="4" fill="{color}" '
                 'stroke="#ffffff" stroke-width="1.3"/>')
    def panel(x0,x1,maxgain,maxcost,ticks,yticks):
        X = lambda x:x0+x/maxgain*(x1-x0)
        Y = lambda y:369-y/maxcost*245
        for t in yticks:
            line(x0,Y(t),x1,Y(t))
            text(x0-12,Y(t)+5,t,14,mid,'end')
        line(x0,124,x0,369,mid)
        line(x0,369,x1,369,mid)
        for t in ticks:
            line(X(t),369,X(t),375,mid)
            text(X(t),394,t,14,mid,'middle')
        text((x0+x1)/2,424,'换址收益（百分点）',15,ink,'middle')
        return X,Y
    def curve(X,Y,left,right,func,color,dash='none'):
        pts = []
        for i in range(121):
            u = left+(right-left)*i/120
            pts.append(f'{X(u):.2f},{Y(func(u)):.2f}')
        s.append('<polyline fill="none" stroke-linejoin="round" stroke-width="3" '
                 f'stroke="{color}" stroke-dasharray="{dash}" points="'+' '.join(pts)+'"/>')

    text(30,37,'保留换址收益需要付出多少额外遗憾',23,ink,weight=700)
    for x,c,d,label in [(490,blue,'none','逐索引上限'),(663,orange,'8 4','平均上限'),
                        (813,ink,'none','两条曲线重合')]:
        line(x,30,x+30,30,c,3,d)
        text(x+39,36,label,15,ink)
    line(30,58,970,58)
    text(73,95,'最小额外遗憾的 1/B 系数',17,ink,weight=600)
    text(667,95,'逐索引系数减平均系数，乘以 1,000',16,ink,weight=600)
    X,Y = panel(74,588,5.45,.07,range(6),[0,.01,.02,.03,.04,.05,.06,.07])
    for x,c in [(hard,blue),(soft,ink)]:
        line(X(x),Y(0),X(x),Y(costs(x)[0]),c,1,'3 3')
    curve(X,Y,0,soft,lambda t:costs(t)[0],blue)
    curve(X,Y,0,soft,lambda t:costs(t)[1],orange,'8 4')
    curve(X,Y,soft,ceiling,lambda t:costs(t)[0],ink)
    for x,c in [(hard,blue),(soft,ink),(ceiling,ink)]:
        dot(X(x),Y(costs(x)[0]),c)
    text(X(ceiling)-11,Y(costs(ceiling)[0])+4,'5.2473，0.066802',14,ink,'end')
    text(X(soft)-8,Y(costs(soft)[0])-13,'3.1209 后重合',14,ink,'end')
    text(X(hard)-8,Y(costs(hard)[0])-13,'2.2809',14,blue,'end')
    U,V = panel(670,961,3.25,4,[0,1,2,3],[0,1,2,3,4])
    curve(U,V,0,soft,gap,plum)
    line(U(2),V(0),U(2),V(gap(2)),plum,1,'3 3')
    dot(U(2),V(gap(2)),plum)
    text(U(2)+8,V(gap(2))-5,'2.6468',14,plum)
    text(30,465,'适用条件为 B 趋于无穷且 B/n 趋于零。额外遗憾相对于无复用上限的有限长度最优值计算。',15,mid)
    s.append('</g></svg>')
    return '\n'.join(s)+'\n'


if __name__=='__main__':
    sys.stdout.buffer.write(render().encode('utf-8'))

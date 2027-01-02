# B2544｜第二峰在唯一边上的解析根及真实门槛交点

继续 [第 7997 节](https://chatgpt.com/space/page_593f277eeb6081918d8b477c1be461ec)。先把真实的 H_Y 写成解析方程。参考参数固定 u=1/4、β=β₀=γ/α。其后 (h,β) 在 (0,β₀) 的充分小邻域，h>0。无须先限制 ζ_X、ζ_Y。
# 7999　定理 2544 · 第二峰也只在一条边上取到
对高坐标位置为 2 的帽顶点 r₂，令
```math
Q_i^{[2]}=\mathbf 1_i/p_i-r_2\quad(i=1,3),
         \qquad r=r_2+xQ_1^{[2]}+yQ_3^{[2]} .
```
邻近 r₂ 的可行域正是 x,y≥0，与 (5292) 同理。第二峰的比值最大点唯一，恰为
```math
\begin{split}
  \widehat r&=r_2+\widehat x Q_1^{[2]},\qquad
       \widehat x=h\,\chi(h,\beta),\qquad \chi(0,\beta_0)>0,\\
  \partial_x\,\frac{v-V(r)}{\|b(r)-B_\star\|}
                    \bigg|_{(\widehat x,0)}&=0 .
 \end{split}                                                     \tag{5333}
```
χ、hH_Y、hH_X 都在 (0,β₀) 附近解析延拓。hH_Y 在 h=0 的值为 γ/β，故真实相碰方程 H_X=H_Y 有唯一局部解析根 β_c(h)，β_c(0)=β₀。
# 8000　分母比值的局部严格凸性
记 F=(v−V(r))/‖b(r)−B★‖。在参考输入 x=y=0，分子和一阶导数都为零，分母为 D_b>0。因此 D_b 倍 Hessian 正是 [第 7947 节](https://chatgpt.com/space/page_684e65e96fec81918554be0ad189ebab) 的 −D²V 在两条方向上的矩阵 M。它正定。故可缩小邻域使 F 一致严格凸，由第 7950 节，全部最小点必在此邻域。令 x 的偏导为零、y=0，在 (0,β₀) 附近由隐函数定理给解析解。h=0 时它恒为零，故可提取 h 因子。只需验证 χ>0 和 y 偏导的严格正号。

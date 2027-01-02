# B3995｜不预设次要分支的尺度，先由费用推出它至多为 g 阶

接 [(8495)–(8496)](https://chatgpt.com/space/page_f0ab246dabe08191a480e50cd3f9df0c)。为证明二阶下界，可只考察满足 O≤Vg+C s⁴ 的规则，C 取任意大于目标二阶常数的固定数。所有下述 O 符号中的常数可依赖 C、先验和五个给定函数，不依赖标签及其支撑。
# 10714　粗倾斜
先取 μ=√2。记 Y=∑ c_i h_i，令 ν⁰ 为先验乘 exp(∑ s² c_i h_i/e_i) 后归一所得，R⁰=E D(f∥ν⁰)。由 [(8445) 的精确恒等式](https://chatgpt.com/space/page_7ed4441d3b988191801ddd85294fbc10)，平均线性项是 s²E∑ c_i S_i。对数归一常数到三次为 s²∑ c_i²/2+s³∑γ_i c_i³/6+O(s⁴)。在 M 上 a、b 的三次项平均为零。X 项按 M 单独看可能不为零，连同 N 项一起按全局平均才保证为零。H_j 的地址在决定读取时仍公平。C 上若将其概率以 1−P(H∣X,a 完整值) 代替，地址的整体反号使平均为零，差额至多常数乘 P(ML)。N 上其余项只需有界。故
```math
\begin{split}
 O={}&Vg+R^0+\tfrac12s^2\left[
      (4+2\sqrt2-V)w+\tfrac12m^2 P(ML)\right]\\
      &+O(s^4+s^3(w+P(ML))).
 \end{split}
 \tag{8497}
```
前两个概率的系数严格正。吸收误差得
```math
w+P(ML)=O(s^2),\qquad R^0=O(s^4),\qquad
                      E\sum_i |S_i-c_i|=O(s).
 \tag{8498}
```
末式由 E_ν⁰ h_i/e_i=c_i+O(s)、Pinsker 及 Cauchy 不等式得到。
# 10715　主分支质量
由 (8495) 代入 c_b，P(MH)=p+O(s)。在 MH 中 S₀−S₁ 与所读 y_j 的积分为零，因为在两同号角的差为零，且另一地址未读，可把对角的积分乘二。代入 c 后即得 P(MH₀)−P(MH₁)=O(s)。H 在读取地址前已决定，C,H,L 中两个异号角合计分别占各自质量的一半。于是
```math
P(MH_j)=p/2+O(s),\qquad P(MCA)=(1-p)/2+O(s).
 \tag{8499}
```
这些是推得的概率，不是对比较的对称性假设。

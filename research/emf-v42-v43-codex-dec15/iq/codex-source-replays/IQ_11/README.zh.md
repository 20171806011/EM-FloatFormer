# 11 位旧记忆和五次新读出

**总问题仍未决。** 本次给出逐标签的排除条件、36 张完整表及一般两点松弛的反例。保留两位总异或的编码需至少 2067 个标签。允许非线性编码及任意读出。11 位时整族失败率至少 1.0227540642%。证明留出了每个标签分别交换各符号的两位、直接冲突配对和不同标签分别使用均衡配对的自由度。详见 PROOF.zh.md。BARRIER.zh.md 说明尚缺的条件及下一条可证伪路线。

## 最短复算

在 IQ_11 目录中，用 Python 3.10 或更高版本的标准库即可。不要关闭断言。

~~~bash
sha256sum -c SHA256SUMS
python3 -I -B verify.py
python3 -I -B families.py
python3 -I -B toy.py
python3 -I -B two_point.py
~~~

verify.py 可单独取走使用。它核对 1216865 个位置组成、192 个离散高斯下界、最终标签数与失败率。π 的下界由 Machin 恒等式及交错级数给出，log 用二进制缩放和 atanh 级数的几何余项包围。Q 的两个自变量向上舍入到十万分位，再对 exp(−u) 用偶数阶 100 的 Taylor 上界逐项积分，Q 向下取至 10⁻¹⁵。数值部分只用整数和有理数。全部编码器的量词与谱推导见证明文件。

families.py 核对严格超出旧表的例子、旧 12 位表的包含关系、每张保留表的两条完整计数路径和失败率。toy.py 在三个四元符号的固定异或类中遍历 65536 个子集，核对全部 105 个距离二独立集的配对和式 (5)。two_point.py 检查松弛解，不能当作真实编码。

reference.txt 是四个程序按上述顺序的合并输出。以下命令分别重建 gaussian.tsv、spectral.tsv、table.tsv、retained.tsv。table.tsv 是 36 张表中失败下界最弱的一张，依然被排除。

~~~bash
python3 -I -B verify.py --tails
python3 -I -B two_point.py --masses
python3 -I -B families.py --columns
python3 -I -B families.py --search
~~~

## 搜索边界和复现

LOCK.zh.md 在优化前写入，SHA-256 为 f70edf341baecabaa02b7f215683c5eada1cbdadf41f86640bea37a0f0462ce3。原定最多 4 核、8 GiB 工作内存、28800 CPU 秒。实际三个搜索进程并行，每个进程另限 130 CPU 秒和 512 MiB 虚拟内存。外层每种位数跑 12 个起点，每个起点 700000 次提案，固定种子 115。共 25200000 次提案，另两次重放相同搜索流以保存所有起点候选及验证。三次运行的九个搜索进程合计约 166 CPU 秒，含用户和系统时间。这个数不含编译、开发、探索性线性规划或证书复算。其余步骤没有全程实测资源曲线。没有测量设备能耗。

保存各起点退火过程中记录的最佳已接受表，每张表枚举 165024 个编辑，总计 5940864 个表与编辑组合。没有将提案次数作为独立样本。搜索只用双精度代理目标，表的排除取决于精确证书。表数有限，不代表所有二元表。三个原始日志中的 TABLE 行保存外层三元组。没有使用任何波形、权重、训练、GPU 或网络。

可选重放使用 g++ 14.2.0。在不同平台上浮点退火轨迹可能变化。权威的表输入是随包保存的 TABLE 行，验证不依赖浮点重放。

~~~bash
scratch=$(mktemp -d)
g++ -std=c++17 -O3 -march=native search/sweep.cpp -o "$scratch/sweep"
for k in 7 8 9
do
  (ulimit -t 130 && ulimit -v 524288 && "$scratch/sweep" "$k" 115 12 700000) > "$scratch/run$k.txt"
  cmp "$scratch/run$k.txt" "search/run$k.txt"
done
~~~

未通过的尝试保留在 BARRIER.zh.md 和 retained.tsv。复核旧表时首次误取的是旧 16 位表摘要，断言拒绝了它。随后按原归档中 R=5 且宽度 12 的条目核对，正确列摘要为 b9037ecc0f6d931bef32f7f3d700f62a9b49af5d545967296d5bdc5f15f909dc。此项未改动矩阵或判决门槛。

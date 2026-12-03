# Chebyshev ψ 左端小段的整数筛计算

在 $[10^{12},1.01\times10^{12}]$ 上取 $4{,}000{,}000$ 的整数步长。离线程序用整数筛和有向定点运算给出每个网格端点的 $\psi(b)-b$ 上界。2,500 个筛块共计 361,840,208 个素数和 370 个指数至少为 2 的素数幂。最大的端点上界小于 $152{,}500$，出现在 $b=1{,}001{,}880{,}000{,}000$。起点的计算区间是 $[22{,}282.9761,52{,}948.3237]$，此处显示的两个端点向外取整。[复算程序](../../scripts/compute/psi_left_interval_probe.cpp)

设 $A=10^{12}$。利用 $\log(N!)=\sum_{j\le N}\psi(\lfloor N/j\rfloor)$，由 Möbius 反演得到

$$
\psi(A)=\sum_{j\le A}\mu(j)\log(\lfloor A/j\rfloor!).
$$

程序按 $\lfloor A/j\rfloor$ 分组。用线性筛求 $5\times10^7$ 以下的 Möbius 前缀和，再用 $M(q)=1-\sum_{j=2}^{q}M(\lfloor q/j\rfloor)$ 递归计算较大参数。绝对分母固定为 $D=2^{50}$。将对数参数按 2 的整数幂约到 $[1,2]$，再取 $y=(z-1)/(z+1)\le 1/3$。对 $\log z=2\sum_{k\ge0}y^{2k+1}/(2k+1)$ 保留 20 项，余项小于 $3^{-41}<1/D$。每次整数除法分别向下和向上取整。阶乘使用 Robbins 余项 $0<r_n<1/(12n)$，圆周率使用 $3.1415926<\pi<3.1415927$。[Robbins 原文](https://doi.org/10.2307/2308012) · [固定版 Mathlib 圆周率界](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Pi/Bounds.lean)

对每个筛块 $(a,b]$，按不超过 $\sqrt b$ 的素数筛去合数。每个素数的权重统一向上放宽至 $\log b$，其余素数幂各记入底数的对数。所得最大上界为 $171698909265690474442/D$，低于可用的端点预算 $1{,}716{,}000$。这个预算来自目标右侧在全段的最小值 $5{,}716{,}000$ 与最大网格步长 $4{,}000{,}000$ 的差。由 $\psi$ 的单调性，块中任意整数 $n$ 满足 $\psi(n)-n\le\psi(b)-b+(b-n)$。

## 复算

从仓库根目录运行。编译器需要支持 128 位整数。程序读取命令行参数并输出网格数据，复算无需下载数据。

```powershell
g++ -std=c++17 -O3 -Wall -Wextra -static scripts/compute/psi_left_interval_probe.cpp -o psi_left_interval_probe.exe
.\psi_left_interval_probe.exe --self-test
.\psi_left_interval_probe.exe --check-left > psi_left_interval_probe.csv
```

网格输出的三列依次是右端点、块内素数个数、$D$ 倍端点误差上界。自测用试除独立重算小素数表、六个小规模直接 $\psi$ 和三个长度为 20,000 的高位筛块。一次本机运行的起点计算约 12 秒，分段筛约 32 秒。

## Lean 核验

Lean 4.36.0 核验了 Möbius 商分组、Mertens 函数递推、Stirling 有效上界、实数网格覆盖，以及素数计数表的全部累积权重不等式。计数表中的 2,500 个值来自上面的分段筛。完整的 Lean 数值重放仍需核验每块的实际素数计数，并在 Lean 中得到 $\psi(10^{12})-10^{12}\le53{,}000$。[Möbius 恒等式](../../lean/proofs/mertens-upper/PsiFactorialIdentity.lean) · [Stirling 上界](../../lean/proofs/mertens-upper/PsiFactorialBounds.lean) · [网格算术](../../lean/proofs/mertens-upper/PsiLeftGridData.lean)

## 文献对全段的覆盖

Büthe 定理 2 给出 $|x-\psi(x)|\le0.94\sqrt{x}$，适用于 $11<x\le10^{19}$。在整个目标区间上，$6.836\times10^{-6}\sqrt n-1.12\ge5.716>0.94$。因此文献定理直接推出本题的全段 $\psi$ 估计，也覆盖左端小段。Lean 核验了这一推论，固定的上游快照仍缺覆盖 $10^{12}$ 的 Büthe 定理形式化证明。[Büthe 定理 2](https://arxiv.org/html/1511.02032v2#S1.Thmtheorem2) · [Lean 推论](../../lean/proofs/mertens-upper/PsiLeftGrid.lean) · [参考文献](../../papers/psi-left-interval-2026-12-03.bib)

# 在题目区间内双重计数真实素数对

[WindowPairAggregate.lean](../../lean/scratch/mixed-circle/WindowPairAggregate.lean)
在 Lean 4.36.0 下证明以下无条件结论。令

\[
T=\{n\in[L,C]: 2\mid n\},\qquad
R(n)=\#\{p\in I:p,n-p\in\mathbb P\}.
\]

| 指标 | 核验下界 |
|---|---:|
| \(\sum_{n\in T}R(n)\) | \(7.2468\cdot10^{28}\) |
| \(\sum_{n\in T}\operatorname{mass}(n)\) | \(1.25\cdot10^{32}\) |
| \(\max_{n\in T}R(n)\) | \(570\,000\,000\,000\) |
| \(\#\{n\in T:R(n)\ge10^{11}\}\) | \(2\,200\,000\,000\,000\) |
| \(\#\{n\in T:\operatorname{mass}(n)\ge173708000000000\}\) | \(2\,200\,000\,000\,000\) |

## 为什么先固定第二个素数

直接固定 \(p\in I\)，所得 \([L-p,C-p]\) 对现有初等计数界过短。
改为先固定第二个素数 \(q\)。使用
[已核验的切比雪夫估计](chebyshev-reflected-prime-floor-2026-12-19.md)，
对 \(a\le b\le C\)、\(b\ge30\) 有

\[
43\,\#((a,b]\cap\mathbb P)\ge
0.92129 b-1.07685 a-2200000000000.
\]

选择

\[
Q=(2.899H,3.407H]\cap\mathbb P,\qquad
P_q=(\max(H/2,L-q),\min(H,C-q)]\cap\mathbb P.
\]

第一式给出 \(|Q|\ge396000000000000\)，并对所有 \(q\in Q\) 给出
\(|P_q|\ge183000000000000\)。这两次应用均化为整数线性不等式。
忽略 \(p=L-q\) 的可能配对只会减小计算出的下界。

对每个 \(q\in Q, p\in P_q\)，两者俱为奇素数，\(p\in I\)，
\(n=p+q\in T\)。映射 \((q,p)\mapsto(n,p)\) 是单射，故

\[
\sum_{n\in T}R(n)\ge\sum_{q\in Q}|P_q|
\ge396000000000000\cdot183000000000000.
\]

## 从总数到许多目标

把偶数 \(n\) 映到 \(n/2\)，得到 \(|T|\le126502555013873665\)。
若所有 \(R(n)\) 都小于 5700 亿，总量即小于已证下界。

进一步，由 \(\log p\ge40\) 对 \(p\in I\) 成立，
以及 \(\theta(H)\le\psi(H)\le1.07685H+1000\sqrt H\)，
得到每个 \(R(n)\le27000000000000000\)。令
\(G=\{n\in T:R(n)\ge10^{11}\}\)，于是

\[
\sum_{n\in T}R(n)\le10^{11}|T|+27000000000000000\,|G|.
\]

这就给出 \(|G|\ge2200000000000\)。对数权重的两条结论使用已核验的
\(1737.08 R(n)\le\operatorname{mass}(n)\)。

## 范围和复核

所有目标都限制在原始闭区间内。这个结果允许其他目标拥有很少甚至零组表示，
尚未给出所有偶数的逐点下界。即使有 5700 亿组表示，也不足以达到旧的
143920000000000 组计数预算。

依次编译 MixedOrthogonality.lean、ChebyshevThirty.lean、WindowPairAggregate.lean。
五个主定理的公理报告均只含 propext、Classical.choice 和 Quot.sound。

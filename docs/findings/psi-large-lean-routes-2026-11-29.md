# 大区间切比雪夫 ψ 界的 Lean 路线

任务 `cut-3034fd8e483ce423767f8842` 要求在 $[10^{15},10^{19}]$ 上证明 $|\psi(x)-x|\le0.94\sqrt{x}$。以下检查针对三个单侧子题能否独立解决。

## 协作仓库可复用的结果

- `RhSchoenfeldPsi` 已经形式化完整 RH 推出的 $\sqrt{x}(\log x)^2/(8\pi)$ 界。按 $\sqrt{x}$ 的倍数计，目标区间的两端分别约为 47.47 和 76.16。这条定理给出的常数超过目标系数 0.94。 [RhSchoenfeldPsi.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9348f366/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean)
- `ZetaTruncatedExplicitPsi` 已经形式化无条件的加权显式公式。它证明有限零点集存在，并给出加权和的截断误差 $2x^2(\log T+5)/T+4x$。结论适合做分析起点。定理没有给出这个零点集的可计算枚举，也没有给出其相位和在整个区间的数值包络。 [ZetaTruncatedExplicitPsi.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9348f366/lean/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean#L866)
- `Cutb1a8b7654d14bb9a04ee11e0` 以同一个 $[10^{14},10^{19}]$ 区间的两条单侧界为前提，其中下侧前提正是本次的 `cut-f6cbb030`。`Cuta48ab1cc0295abff0b38236e` 以本次 $[10^{15},10^{17}]$ 的上侧界为前提之一。使用这两条归约仍会留下原来要证明的单侧界。 [双侧归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9348f366/lean/Conjectures/Cuts/Cutb1a8b7654d14bb9a04ee11e0.lean) · [上侧归约](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9348f366/lean/Conjectures/Cuts/Cuta48ab1cc0295abff0b38236e.lean)

## 加权和与原函数的有限差分

定义 $A(x)=\sum_{1\le n\le\lfloor x\rfloor}(x-n)\Lambda(n)$ 和 $R(x)=A(x)-x^2/2$。对 $0\le u\le v$，逐项用 $\Lambda(n)\ge0$，得到

$$
(v-u)\psi(u)\le A(v)-A(u)\le(v-u)\psi(v).
$$

因此对 $0<h\le x$，分别有

$$
\begin{aligned}
\psi(x)-x &\le \frac h2+\frac{R(x+h)-R(x)}h,\\
x-\psi(x) &\le \frac h2+\frac{R(x-h)-R(x)}h.
\end{aligned}
$$

两条差分若都不超过 $h(0.94\sqrt{x}-h/2)$，即可推出目标。例如选 $h=\sqrt{x}/2$ 时，需要对两个有向差分分别认证上界 $0.345x$，并覆盖靠近目标区间端点时的 $x\pm h$。归约本身只涉及有限和、实数代数与自然数下取整。 [Lean 源码](../../lean/proofs/psi-finite-difference/PsiFiniteDifference.lean)

2026 年 11 月 29 日，使用协作仓库固定的 Lean 4.36.0 和 Mathlib 对该文件执行 `lake env lean`，退出码为 0。

## 逐点使用现有截断误差的障碍

若把 $4x$ 当作彼此独立的两点误差，在前向差分中，即使把零点和与截断尾项都当成精确已知，仍要支付

$$
\frac h2 + \frac{4(x+h)+4x}{h}
=4+\frac h2+\frac{8x}{h}\ge4+4\sqrt{x}.
$$

不等式由 $(h-4\sqrt{x})^2\ge0$ 得到。相同的计算给出后向差分的开销至少为 $4\sqrt{x}-4$。若只对截断项 $E_T(x)=2x^2(\log T+5)/T$ 使用同样估计，前向差分支付的系数也至少为 $2\sqrt{E_T(x)/x}$。在 $x=10^{19}$ 且 $T=10^{11}$ 时，这一系数约为 155765。此计算只排除把现有逐点误差直接代入两点差分的做法。

源码中 `SchoenfeldRH.Explicit.explicit_formula_real` 保留了精确的线性项、常数项和平凡零点项。在线性项作差取商后得到的系数是 $-\log(2\pi)$，常数作差为零。用已有的 `ZetaTrivialSeries.bound` 分别估计两点，平凡零点校正项在作差取商后至多贡献 $2/h$。保留这些结构可以去掉 $4x$ 障碍，但仍需对非平凡零点的差分在整个目标区间作联合估计。 [精确公式代码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9348f366/lean/Conjectures/Goldbach/ZetaTruncatedExplicitPsi.lean#L448)

Büthe 的定理 2 已经在纸面上覆盖目标区间。原文第 6 节使用截断零点表、多点评估和插值建立区间界。复用纸面路线还需要能够由 Lean 核验的零点定位和完备性证书、带误差预算的相位求和，以及把离散计算推广到全区间的引理。 [Büthe 2018，定理 2 和第 6 节](https://arxiv.org/pdf/1511.02032v2)

# 加权能量改进主弧上界

日期：2026-12-20

## 新的内核核验结果

`lean/scratch/mixed-circle/MajorArcOptimizedEnergy.lean` 已通过 Lean 4.36.0。
对任意 `U ⊆ [0,1]`，不再使用对称的粗略乘积界，而使用

\[
xy\le \frac34x^2+\frac13y^2
\]

以及已核验的两窗 Parseval 上界

\[
\int|S_I|^2\le26H,\qquad \int|S_J|^2\le54H.
\]

得到

\[
|\operatorname{coeff}(U,n)|\le \frac{75}{2}H.
\]

因此对主弧有严格逐点上界

\[
\operatorname{coeff}(M(105),n)<38H.
\]

与窗口配对权重下界结合，`signed_of_energy75half_and_pairs` 给出一个新的
条件闭环。若

\[
\#\{p\in I:p,n-p\text{ 均为素数}\}
\ge21\,731\,871\,876\,942\,916,
\]

则原目标成立。阈值的严格有理数检查也已在 Lean 中通过。

## 影响

这比先前的 `40H+1` 上界进一步降低了约 6%，但仍高于连续主弧模型的约
`0.66H`。路线二现在有一个完全无条件的逐点能量上界，剩余差距主要是
能量估计与主弧算术相消之间的差距，以及路线一的真实素数对下界。

该上界不能和目前 `1.221·10^15` 个四因子位置的筛法证书直接组合，因为仍
存在 parity problem。

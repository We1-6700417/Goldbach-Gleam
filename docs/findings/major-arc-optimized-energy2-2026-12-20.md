# 主弧能量预算进一步收紧

`MajorArcOptimizedEnergy2.lean` 用两个窗口的已核验 Parseval 界

\[
\int_0^1 |S_I|^2\le 26H,\qquad \int_0^1 |S_J|^2\le54H
\]

以及有理加权不等式

\[
xy\le \frac{18}{25}x^2+\frac{25}{72}y^2
\]

得到任意可测 `U ⊆ [0,1]` 的

\[
|\operatorname{coeff}(U,n)|\le \frac{3747}{100}H.
\]

因此对 `M(105)` 有严格上界

\[
\operatorname{coeff}(M(105),n)<37.471H.
\]

结合已核验的配对质量下界，若

\[
\#\{p\in I:p,n-p\text{ prime}\}
\ge 21\,427\,337\,831\,303\,107,
\]

则目标不等式成立。Lean 文件在 Lean 4.36.0 下通过内核检查，依赖仅为
`propext`、`Classical.choice` 和 `Quot.sound`。

该结果仍不能提供缺失的逐点真实素数对计数。它把路线一所需阈值从
`21,731,871,876,942,916` 降至上述数值，约减少 1.40%。

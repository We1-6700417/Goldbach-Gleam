# 三路线联合闭环记录

日期 2026-12-19

## 新的核验证书

`lean/scratch/mixed-circle/ThreeRouteClosure.lean` 已用 Lean 4.36.0 编译通过，并且 `#print axioms` 只显示 `propext`、`Classical.choice` 和 `Quot.sound`。

文件给出两个结果。

` signed_of_phase_budget ` 把补弧的相位预算接到原目标。若存在偶平移 `n+2q`，且

\[
\int_{[0,1]\setminus M(105)}\|S_I(t)S_J(t)\|\,|e(qt)^q-1|\,dt\le \delta
\]

以及

\[
-H/4+\delta<\operatorname{smooth}(0,n+2q),
\]

则目标点的 signed coefficient 大于 `-H/4`。这里使用的是逐点相位变化引理，而不是区间平均。

` signed_of_three_route_inputs ` 把两个闭环做成一个析取定理。第一分支是主弧模型误差、主弧模型上界和窗口素数对计数。第二分支是相位预算和邻点好值。任意一个分支都直接推出原目标。

## 数值接口

主弧分支使用已有预算

\[
\operatorname{coeff}(M(105),n)<0.73H,
\qquad
277000000000000\le\#\operatorname{pairs}(n).
\]

模型接口只需

\[
\mathrm{model}\le0.725H,
\qquad
|\operatorname{coeff}(M(105),n)-\mathrm{model}|<0.005H.
\]

补弧分支目前有

\[
\int\|S_I S_J\|\le40H,
\qquad
\int\|S_I S_J\|\,|e(qt)^q-1|\le80H.
\]

因此现有能量只给出 `δ=80H` 的预算。盒平均好值的上界为 `40H`，无法满足 `-H/4+80H < smooth`。这说明联合定理已经闭合逻辑，但仍需要一个小于约 `40.25H` 的逐点相位预算，或者直接的补弧下界。

## 仍缺少的输入

三路线联合定理没有把平均密度改写成逐点结论。第一分支仍缺少所有目标 `n` 的窗口真素数对下界。第二分支仍缺少所有目标 `n` 的严格主弧模型误差。第三分支仍缺少小相位预算或直接逐点补弧估计。


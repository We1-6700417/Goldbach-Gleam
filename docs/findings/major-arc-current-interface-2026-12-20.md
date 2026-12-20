# 主弧逐点接口审计（2026-12-20）

本记录整理路线二当前能直接核验的输入，以及它们与目标系数之间的严格接口缺口。官方目标文件没有修改。

## 已有的无条件预算

`MajorArcOptimizedEnergy2.lean` 由两个窗口的 Parseval 界

\[
\int_0^1 |S_I|^2\le 26H,\qquad
\int_0^1 |S_J|^2\le 54H
\]

和
\[
xy\le \frac{18}{25}x^2+\frac{25}{72}y^2
\]

推出任意 measurable `U` 的
\[
|\operatorname{coeff}(U,n)|\le 37.47H.
\]

因此 `coeff (M(105),n) < 37.471 H`。结合已核验的单个配对权重下界，仍需要至少
\[
21\,427\,337\,831\,303\,107
\]
个指定窗口中的真实素数对。这个能量估计没有提供素数对计数。

## 官方有限主弧模块的量词

`FiniteMajorBmorConditionalEnergy` 假设对所有 `3 ≤ q ≤ 105`、约化剩余类和 `m ≥ 8·10^9` 的显式算术级数误差，并要求
\[
n\ge 4\cdot 10^{18}
\]
才输出 `U n ≤ 3n/40`。在目标范围 `L ≤ n ≤ C` 中，这一条件只可能在 `n=C` 成立，因为 `C=4·10^18`。`FiniteMajorFixedModelBounds` 还要求 `30 ∣ n`，而 `C ≡ 10 (mod 30)`，所以目标区间内没有可实例化的点。上述区间交集和整除结论已有 Lean 证书
`FiniteMajorTargetIntersection.lean` 与 `MajorFixedModelRangeObstruction.lean`。

`FiniteMajorForwardMargin`、`FiniteMajorPhaseBmorThreeRanges` 和
`FiniteMajorPhaseBmorTailCutoff` 仍作用于前缀 von Mangoldt 和。它们没有把 `U n` 识别为题目中两个非对称窗口的有限素数指数和，也没有给出 `coeff (M(105),n)` 的逐点上界。

## 模型和弧集合的两个严格缺口

启发式残数类探针显示 `3 ∣ n` 时模型会有奇异级数增益，例如 `n=L+8` 的模型约为 `1.7718649H`。因此统一假设 `model ≤ 0.725H` 不可能覆盖所有整除类，必须按小素数整除类型给出逐点模型上界。该探针不是证明输入。

官方 `MajorArc*` 模块使用随 `n` 变化的弧高度
\[
Q(n)=(\log_2(n+2))^2,
\]
而题目固定使用 `M(105)`。新证书 `AdaptiveArcInclusion.lean` 已证明在目标范围内，按同一中心和宽度定义的固定几何集合 `arcs 105` 包含于自适应集合。这个集合包含关系仍不能比较带符号的复积分系数，也没有把前缀 von Mangoldt 和转换成题目的有限窗口系数，因此不能直接实例化到目标。

## 结论

路线二当前最强的可核验结果是无条件的 `37.471H` 绝对预算，以及若干依赖外部 AP 假设的前缀 von Mangoldt 结论。要闭合目标，至少还需要：

1. 对每个 `L ≤ n ≤ C`、按整除类给出的真实有限窗口模型上界；
2. 真实有限素数指数和与该模型的逐点误差预算；
3. 把几何集合包含关系提升为带符号系数的逐点误差预算，并严格连接固定 `M(105)`；
4. 同时提供指定窗口真实素数对的逐点下界。

因此本审计产生了精确的接口障碍，但没有把路线二闭合为原命题证明。


# 逐点桥接证书

研究台命题 `L-goldbach-finite-circle-mixed-prime-signed-complement` 当前仍未证明。官方 `prepare-task` 返回的冻结目标哈希为

`38c1ac69d41ad8b9525fa6a5efa05a4e2a5a1a0e00ecdc8fe7174eed570058a7`。

本地文件 `lean/scratch/mixed-circle/MixedOrthogonality.lean` 在 Lean 4.36.0 和当前 Mathlib 搜索路径下通过编译。它导出 `signed_identity`、`signed_iff` 和 `count_thresholds`。其中 `signed_iff` 已把待证符号下界精确改写为

`coeff(M(105),n) - H/4 < mass(n)`。

再与主弧地板 `H/4 ≤ coeff(M(105),n)` 做实数线性推理，就得到 `0 < mass(n)`。有限和中每项是两个素数的正对数权，因此这会提取出精确窗口内的一对素数。这个桥接在数学上是完全形式化的，缺少的是前提中的逐点符号下界。

## 当前缺口

官方任务的 `imports` 为空。已有盒平均证书只给出许多平移位置上的成功点，不能给定每个原始偶数。仓库中的主弧模型和素数幂替换结果同样没有提供真实双窗素数配对质量的逐点下界。因此不能把目标文件中的 `sorry` 替换成未经证明的占位项。

官方状态接口在 2026-12-18 返回 `proved=false`、`claims_closed=false`，当前认领仍处于工作状态。

同一接口对题面引用的父任务 `L-goldbach-even-prime-pairs-up-to-4e18` 返回 `proved=false` 且 `claims_closed=true`，并明确说明全区间有限证书尚未收齐。这个父任务不能作为本题的现成输入。

## 数值阈值桥接

新增的 `lean/scratch/mixed-circle/PairCountBridge.lean` 已在同一工具链下通过内核检查。它证明了一个明确的充分条件。若逐点有

`coeff(M(105),n) < 1737.08 * 143920000000000 + H/4`

并且精确窗口内的双素数对数至少为 `143920000000000`，则原题的符号补偿不等式成立。阈值来自

`(H/4) / 1737.08 < 143920000000000`。

这只是把剩余义务数值化，并没有证明这两个逐点前提。盒平均证书不能替代这个对每个原始偶数的配对计数下界。

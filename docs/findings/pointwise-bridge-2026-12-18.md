# 逐点桥接证书

研究台命题 `L-goldbach-finite-circle-mixed-prime-signed-complement` 当前仍未证明。官方 `prepare-task` 返回的冻结目标哈希为

`38c1ac69d41ad8b9525fa6a5efa05a4e2a5a1a0e00ecdc8fe7174eed570058a7`。

本地文件 `lean/scratch/mixed-circle/PointwiseBridge.lean` 在 Lean 4.36.0 和当前 Mathlib 搜索路径下通过编译。它导出两个桥接定理。

* `mass_pos_of_major_and_signed` 将已知主弧下界 `H/4 ≤ coeff(M(105),n)` 与待证的严格符号补偿下界合并为 `0 < mass n`。
* `constrained_prime_pair_of_major_and_signed` 再由有限和正性提取 `p ∈ I`，其中 `p` 与 `n-p` 都是素数且 `n-p ∈ J`。

证明只使用 `MixedOrthogonality.signed_identity`、有限和的非负性和筛选集成员关系。它没有引入新公理，也没有把平均化结果误作逐点结果。

## 当前缺口

官方任务的 `imports` 为空。已有盒平均证书只给出许多平移位置上的成功点，不能给定每个原始偶数。仓库中的主弧模型和素数幂替换结果同样没有提供真实双窗素数配对质量的逐点下界。因此不能把目标文件中的 `sorry` 替换成未经证明的占位项。

官方状态接口在 2026-12-18 返回 `proved=false`、`claims_closed=false`，当前认领仍处于工作状态。

同一接口对题面引用的父任务 `L-goldbach-even-prime-pairs-up-to-4e18` 返回 `proved=false` 且 `claims_closed=true`，并明确说明全区间有限证书尚未收齐。这个父任务不能作为本题的现成输入。

# 指定窗口的连续有限块见证

日期：2026-12-20

## 新的内核核验结果

`lean/scratch/mixed-circle/WindowPairBlock.lean` 在 Lean 4.36.0 下编译通过。
它用 Mathlib 的递归 Lucas `primality` 证书，为

\[
n=L,L+2,\ldots,L+62
\]

的 32 个连续偶数各给出一个明确的

\[
p\in(H/2,H],\qquad p\text{ 和 }n-p\text{ 都是素数}
\]

见证。窗口成员、差值恒等式和所有大素数的 primality 都由内核检查。
生成程序是 `scripts/compute/window_block_certificates.py`。候选搜索阶段使用
确定性的 64 位 Miller--Rabin，仅用于寻找候选，最终证明不依赖这个搜索结果。

## 数学意义

这把路线一从五个孤立点扩展成一个连续有限块，证明了窗口条件本身没有在
左端点附近立即失效。它仍然只是有限块证书，不能覆盖整个
`[L,C]`，也不能提供 `2.2883·10^16` 级别的逐点配对计数。因此它不能单独
和主弧紧能量桥接闭合原命题。

## 依赖与限制

证书只使用 `MixedOrthogonality` 中的窗口定义和标准 primality tactic。没有修改
官方目标文件，没有使用 `sorry` 或新增公理。将块扩大到全部目标区间仍需要大规模
计算证书或一个真正的非对称窗口 Goldbach 定理。

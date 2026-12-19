# 两窗 Parseval 能量的逐点改进

文件 `lean/scratch/mixed-circle/EnergyWindowTight.lean` 已通过 Lean 4.36.0
内核核验。证明步骤是：

1. 用有限和 Parseval 精确写出每个窗口的能量。
2. 用 `psi_upper`、`psi_thirty_bounds` 和
   `Chebyshev.psi_sub_theta_le` 控制两窗的 \(\theta\) 增量。
3. 得到
   \[
   \int_0^1 |S_I|^2\le 26H,\qquad
   \int_0^1 |S_J|^2\le54H.
   \]
4. 由 \(ab\le a^2+b^2/4\) 得
   \[
   \int_0^1 |S_I S_J|\le 26H+54H/4<40H.
   \]

因此每个可测 \(U\subseteq[0,1]\) 和每个 \(n\) 都有
\[
|\operatorname{coeff}(U,n)|\le40H,
\]
特别地
\[
\operatorname{coeff}([0,1]\setminus M(105),n)\ge-40H.
\]

这条逐点界比原来的 \(117H\) 更强，但仍不能支付题目要求的
\(-H/4\)。要继续走补弧路线，必须利用相位抵消或主弧算术结构，不能只靠
全局 Parseval 能量。

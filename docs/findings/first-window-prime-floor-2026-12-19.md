# 第一窗素数个数的无条件下界

对题面的 \(H=10^{18}\)，写 \(P=\#\{p\in(H/2,H]:p\text{ 为素数}\}\)。
[FirstWindowPrimeFloor.lean](../../lean/scratch/mixed-circle/FirstWindowPrimeFloor.lean)
在 Lean 4.36.0 下证明

\[
P\ \ge\ 5\,555\,554\,555\,555\,555.
\]

这个下界只统计第一窗内的真实素数。它也约束逐点配对数不足时所需的合数个数。

## 证明

令 \(m=H/2\)，\(s=\lfloor\sqrt{2m}\rfloor\)，\(B=\binom{2m}{m}\)。
采用 Mathlib 中 Bertrand 定理的中心二项式系数证明，保留 \((m,2m]\)
中的全部素因子。设 \(f(p)=p^{v_p(B)}\)。对每个素数都有 \(f(p)\le 2m\)。

* \(p\le s\) 的贡献至多 \((2m)^s\)。
* \(s<p\le 2m/3\) 时 \(v_p(B)\le 1\)，贡献至多
  \(\prod_{p\le 2m/3}p\le4^{\lfloor2m/3\rfloor}\)。
* \(2m/3<p\le m\) 时 \(v_p(B)=0\)。
* \(m<p\le 2m\) 时贡献至多 \((2m)^P\)。

Mathlib 的中心二项式下界给出

\[
4^m<mB\le(2m)^{1+s+P}4^{\lfloor2m/3\rfloor}
\le 4^{30(1+s+P)+\lfloor2m/3\rfloor}.
\]

最后一步用了 \(2m=10^{18}\le4^{30}\)。比较指数并代入 \(s=10^9\)，
再用 \(P\) 是整数即可。Lean 只比较指数，无需构造 \(4^m\) 的数值。

## 逐点后果

记 \(R(n)\) 为真实素数对个数。第一窗中的每个 \(p\) 都有 \(n-p\in J\)，
故 \(P-R(n)\) 正好计数互补数为合数的第一窗素数。对给定的 \(n\)，
Lean 证明了下列蕴含。

| 条件 | 结论 |
|---|---|
| \(500R(n)\ge 13P\) | \(R(n)\ge143\,920\,000\,000\,000\) |
| \(20R(n)\ge P\) | \(R(n)\ge277\,000\,000\,000\,000\) |
| \(R(n)<143\,920\,000\,000\,000\) | \(P-R(n)\ge5\,411\,634\,555\,555\,556\)，且 \(500(P-R(n))>487P\) |

前两行是充分条件。目前没有统一的双素数相关性估计来验证它们。
相应的主弧上界也需要另证。第三行只刻画计数门槛失败的后果，
不能用来断言原命题在某个目标失败。

## 复核

证明基于 Mathlib 的 Nat.four_pow_lt_mul_centralBinom、primorial_le_four_pow
和二项式系数素因子次数界，参考源码 Mathlib/NumberTheory/Bertrand.lean。
四条导出定理的公理报告均只含 propext、Classical.choice 和 Quot.sound。
先在同一工具链下编译 MixedOrthogonality.lean，再在其所在目录加入
LEAN_PATH 的环境中编译 FirstWindowPrimeFloor.lean。

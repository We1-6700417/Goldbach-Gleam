# 精确双窗中的逐点五因子计数与质量下界

本页两条结论均已在 Lean 4.36.0 内核中核验。令 \(\Omega\) 按重数计素因子个数，
\[
 W_5(n)=\{x\in I:n-x\in J,\ \Omega(x)\le5,\ \Omega(n-x)\le5\}.
\]
对每个 \(L\le n\le C\) 的偶数，成立
\[
 |W_5(n)|\ge1\,116\,000\,000\,000\,000,\qquad
 \sum_{x\in W_5(n)}\log x\log(n-x)>1.938H.
\]
这个集合允许两边都是合数，不能从它的质量下界推出真素数对的质量下界。与[三因子结果](three-factor-margin.md)相比，本页的算术、区间计数和最终不等式都在 Lean 内完成，没有依赖数值零点验证或外部筛法结果。

## 计数证明

先同时筛两边，把所有不超过 97 的素数列为 \(P\)。对每个 \(p\) 去除 \(x\equiv0,n\bmod p\)，两者相同时只去除一次，记结果为 \(W\)。取
\[
 B=(H/2)\prod_{p\in P}\left(1-\frac{2-\mathbf1_{p\mid n}}p\right),\quad
 E=3^{25}=847288609443 .
\]
因 \(2\mid n\)，\(B\) 不小于把 \(n\) 换成 2 所得的乘积。内核有理数计算给出 \(B\ge9574000000000000\)。由 [WheelInterval.lean](../../lean/scratch/mixed-circle/WheelInterval.lean)，对与 \(\prod P\) 互素的每个模数 \(d\) 和任意同余类 \(r\) 都有
\[
 \left|\#\{x\in W:x\equiv r\bmod d\}-B/d\right|\le E .
\]
特别地 \(|W|\ge B-E\)。

令 \(Q\) 为 \(98\le d<1233\) 且与 \(\prod P\) 互素的全部整数。这足以涵盖该范围中所有素数，不需要逐一判定大表元素的素性。Lean 内核对给定有限列表核验
\[
 |Q|\le177,\qquad \sum_{d\in Q}(\lfloor10^6/d\rfloor+1)\le426000.
\]
对每个 \(d\in Q\) 再去掉 \(0,n\) 两个类，计数损失至多 \(2(B/d+E)\)。由并集上界，存活位置至少有
\[
 B(1-2\cdot0.426)-(1+2\cdot177)E
 \ge 1\,116\,164\,543\,647\,735>1\,116\,000\,000\,000\,000 .
\]
这些位置满足 \(x,n-x\) 都没有小于 1233 的素因子。由 \(1233^6=3513811497679897569>3.5H\)，每边至多有五个素因子。已核验的窗内对数乘积下界 \(1737.08\) 对所有整数位置成立，故质量至少为 \(1.93858128H\)。

## 内核复核

按顺序在同一 Lean 搜索路径中编译下列文件，每个后续依赖项需能找到上一步产生的 olean。

1. [MixedOrthogonality.lean](../../lean/scratch/mixed-circle/MixedOrthogonality.lean) 和 [WheelInterval.lean](../../lean/scratch/mixed-circle/WheelInterval.lean) 给出窗口、权重及区间同余计数。
2. [FiveTable.lean](../../lean/scratch/mixed-circle/FiveTable.lean) 证明小模数覆盖、密度和尾表预算。表格预算的公理列表为空。
3. [FiveSieve.lean](../../lean/scratch/mixed-circle/FiveSieve.lean) 证明 window_count。该计数只需偶性。
4. [FiveFactors.lean](../../lean/scratch/mixed-circle/FiveFactors.lean) 证明 pointwise_five_count、pointwise_five_mass。两条定理只使用 propext、Classical.choice、Quot.sound。

本地检查使用 -DautoImplicit=false、-DrelaxedAutoImplicit=false 与 --tstack=65536。官方模板未改动。

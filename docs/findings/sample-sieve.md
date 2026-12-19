# 互补素数的短区间取样上界

[SampleSieve.lean](../../lean/scratch/mixed-circle/SampleSieve.lean) 证明了对任意自然数 \(a\ge103\)
\[
 \#\{q\ \text{素数}:a<q\le a+30030\}\le4315.
\]
区间左闭右开或左开右闭、端点为实数时，取所含连续整数的最小值减 1 作 \(a\)，只需这些整数都大于 103。这里 \(a\) 无须满足任何同余条件。

记 \(S_P(a,k)\) 为 \((a,a+k]\) 中不被 \(P\) 中任何素数整除的整数个数。对 \(p\notin P\) 有
\[
 S_{\{p\}\cup P}(a,k)=S_P(a,k)-
 S_P(\lfloor a/p\rfloor,\lfloor(a+k)/p\rfloor-\lfloor a/p\rfloor).
\]
第二项所计整数乘 \(p\) 正好是第一项中要删除的整数。其区间长度介于 \(\lfloor k/p\rfloor\) 与 \(\lceil k/p\rceil\) 之间。对每个固定起点，计数随区间长度单调。取空表时下、上界均为 \(k\)，每加入一个新素数就可分别更新
\[
 L'(k)=\max(0,L(k)-U(\lceil k/p\rceil)),\qquad
 U'(k)=U(k)-L(\lfloor k/p\rfloor).
\]
第二个差非负，因为被减数上界覆盖原计数，而减数下界只计算要删除的数。依次加入从 2 到 103 的所有素数，取 \(k=30030\)，由 Lean 内核直接归约得到上界 4315。所有大于 103 的素数均在幸存集中。

若 \(q\) 取题目第二窗中的素数，\(\log q<43\)，则任意上述区间内的 \(\log q\) 总和除以区间长度至多 \(43\cdot4315/30030<6.179\)。这能限制[短区间证明](short-signed.md)第 4 节那类连续取样的密度，单独不能确定某个给定偶数的双素数表示数。

核验版本为 Lean 4.36.0。定理 sample_primes 只依赖 propext、Classical.choice、Quot.sound。

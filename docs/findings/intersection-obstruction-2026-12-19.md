# 边缘计数的交集桥接与有限宇宙障碍

[IntersectionObstruction.lean](../../lean/scratch/mixed-circle/IntersectionObstruction.lean)
在 Lean 4.36.0 下核验了两条结论。

## 一般交集桥

若有限集 (A,B) 都包含在 (U) 中，则

\[
 |A|+|B|\le |U|+|A\cap B|.
\]

在本题中取

\[
 A=I\cap\mathbb P,\qquad
 B=\{p\in I:n-p\in\mathbb P\},\qquad U=I.
\]

并用 (A\cap B=\operatorname{pairs}(n))，得到

\[
 |I\cap\mathbb P|+|B|-|I|
 \le \operatorname{pairs}(n).
\]

所以若能证明两个边缘集合的总大小至少

\[
 |I|+143920000000000,
\]

就能得到计数桥要求的逐点下界。当前已证的边缘下界只有

\[
9,237,000,000,000,000+200,000,000,000,000
=9,437,000,000,000,000,
\]

而 (|I|=500,000,000,000,000,000)，相差约两个数量级。

## 最小 parity 障碍

Lean 还构造了任意 (a+b\le N) 时，
({0,ldots,a-1}) 与
(\{a,ldots,a+b-1\}) 这类两个互不相交的有限集，均包含在 `range N` 中，且大小分别为 (a,b)。

因此只知道两个边缘计数下界，不能推出交集非空。对本题数值，

\[
9,237,000,000,000,000+200,000,000,000,000
\le500,000,000,000,000,000,
\]

该不等式由内核直接核验。这是窗口路线的最小组合障碍，必须增加素数相关性、筛法下界或 Fourier 相消输入。

文件中的 `pair_threshold_from_marginals` 给出可复用的条件桥接，且没有引入公理或占位证明。

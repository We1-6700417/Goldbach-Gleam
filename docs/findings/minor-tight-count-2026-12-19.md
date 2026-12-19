# 补弧紧能量计数证书

`lean/scratch/mixed-circle/MinorTightCount.lean` 已用锁定的 Lean 4.36.0
工具链核验。

精确 Parseval 能量给出

\[
 |\operatorname{smooth}(0,n)|\le 40H,
\]

而原盒平均计数使用的统一上界是 `117 H`。把 `40 H` 接入同一个
`count_above` 证明后，若

\[
 -0.018H\le \operatorname{smooth}(1,n),
\]

则长度 `width = 15\,000\,000\,000\,000\,000` 的平移块中至少有

\[
86\,459\,627\,329\,192
\]

个位置满足

\[
-H/4<\operatorname{smooth}(0,n+2j).
\]

证明只依赖 `propext`、`Classical.choice`、`Quot.sound`。它严格增强了原先的
`29\,600\,000\,000\,000` 个成功位置下界，但仍是块内数量结论。它没有解决
从邻近成功点传递到给定 `n` 的相位局部性缺口。

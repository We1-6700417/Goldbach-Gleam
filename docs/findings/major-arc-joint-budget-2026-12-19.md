# 主弧与窗口质量的联合参数化预算

`lean/scratch/mixed-circle/MajorArcPairBudget.lean` 在 Lean 4.36.0 下通过内核核验。它调用已经核验的 `signed_of_joint_budget`，得到一个具体的联合条件：若对目标偶数 `n`

```text
coeff(M(105), n) < 0.73 H
pairs(n).card >= 277000000000000,
```

则原符号补偿不等式成立。数值核对为

```text
0.73H - H/4 = 0.48H,
1737.08 * 277000000000000 = 481171160000000000,
```

第二项严格超过 `0.48H`，因此预算有正裕量。`pair_threshold_of_major_fraction` 同时把一般的 `alpha H` 主弧上界转化为所需的质量下界不等式。

这些是条件性结论。[真实主弧的逐点估计](major105.md) 给出在 `n=L+2` 时主弧系数超过 `1.58H`，所以不能统一使用这一预算。新文件
[`Major105ResidueBridge.lean`](../../lean/scratch/mixed-circle/Major105ResidueBridge.lean)
按小素因子给出随目标变化的主弧上界和配对门槛接口。


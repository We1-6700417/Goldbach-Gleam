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

修正版连续模型在三个代表点给出约 `0.659H`–`0.722H`。所以 `0.73H` 是略有余量的模型级目标，真正缺少的是把真实有限素数指数和控制到 `0.73H` 以下，并同时证明窗口内至少 `2.77e14` 个素数对。现有 `FixedApThetaHalfBudget` 不能提供这两个逐点输入。


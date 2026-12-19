# 主弧路线的预算差距与模型探针审计

日期 2026-12-19。

## 已核验的 Lean 局部结果

`lean/scratch/mixed-circle/MajorArcBudgetGap.lean` 在 Lean 4.36.0 和完整 `LEAN_PATH` 下通过内核核验。定理 `bmor_budget_le_half_budget` 证明，若 `log m > 5/21`，则

```text
m / (840 * log m) < m / 200.
```

`ten16_log_gap` 用 `Real.one_sub_inv_le_log_of_pos` 核验了 `m=10^16` 已进入此范围。`half_budget_does_not_imply_bmor` 形式化了半预算不能推出 BMOR 预算的逻辑缺口。

BMOR 相位模块要求

```text
|theta(q,a,m) - m / phi(q)| <= m / (840 * log m),
```

而 `FixedApThetaHalfBudget` 只能给出 `m/200`。因此现有两个模块不能直接串接。`FiniteMajorFixedModelBounds` 本身已经核验模型的 `C(n)`、`B(n)` 数字条件，但它只适用于模型，真实指数和还需要 BMOR 误差输入。

## 模型脚本审计

`scripts/compute/major_model_probe.py` 已修正两处问题。

- 大整数相位先计算 `(n*a) % q`，避免把约 `10^18` 的整数直接转成浮点数。
- Simpson 积分网格强制取偶数，并至少使用 2000 个区间，避免旧版 80 点网格对振荡尾项产生明显误差。

修正版仅是连续模型的启发式检查，不是证明。三个代表点的模型系数除以 `H` 约为

```text
n=L             0.722236904927
n=(L+C)/2       0.658915270485
n=C-2           0.659209779920
```

其中 `n=L` 的主要贡献来自 `q=1` 和 `q=2`，各约 `0.4995`，随后 `q=3,6` 各约 `-0.1246`。这些数值说明主弧模型本身在目标规模约 `0.66H` 到 `0.72H`，所以需要把真实模型误差与质量下界一起预算，不能把粗范数界替代为目标上界。

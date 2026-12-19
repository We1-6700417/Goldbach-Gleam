# 主弧条件桥接的参数化 Lean 证书

`lean/scratch/mixed-circle/MajorArcConditionalBridge.lean` 已用 Lean 4.36.0 核验。

定理 `signed_of_model_error_and_pair_mass` 采用任意模型上界系数 `α`、误差系数 `ε` 和配对质量下界 `P`。只要

```text
model <= α H
|coeff(M(105), n) - model| < ε H
α + ε <= 0.73
P <= pairs(n).card
0.48 H < 1737.08 P
```

就推出目标符号补偿不等式。证明只使用已核验的 `signed_of_joint_budget` 和严格实数算术。

特化定理 `signed_of_model725_error005_pairmass` 把当前数值探针对应的预算写成 `α=0.725`、`ε=0.005`。这说明要闭合主弧路线，最小剩余输入可以明确表述为一个统一的模型上界和一个 `0.5% H` 的真实有限指数和误差界，外加配对质量支付 `0.48H`。

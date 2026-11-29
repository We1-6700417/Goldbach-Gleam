# ψ 误差的整数端点归约

`psi_upper_error_iff_at_nats` 将上侧实数界等价地归约到整数点。`psi_lower_error_iff_at_left_limits` 将下侧实数界等价地归约到整数左极限，保留相同的误差常数。下侧等价的范围是整数端点 `1 ≤ a < b` 与系数 `c ≤ 2`，涵盖本项目的 `0.94`。

2026-11-29 在协作仓库固定的 Lean 4.36.0 和 Mathlib 上核验，Lean 退出码为 0。复现命令在 `lean/gp/lean` 下运行。

```powershell
$env:ELAN_HOME = 'D:\math\Goldbach\tools\elan'
$env:Path = "$env:ELAN_HOME\bin;$env:Path"
lake env lean 'D:\math\Goldbach\lean\proofs\psi-integer-endpoints\PsiIntegerEndpoints.lean'
```

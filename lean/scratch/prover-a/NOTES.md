# prover-a（主 agent）的尝试记录

目标：`L-goldbach-cut-67bb9d0a3905be08e07a997a` 的拆题证明，与 `prover-b` 并行、互不参考。

| 时间 | 事项 | 结果 |
|---|---|---|
| 03:18 | `#check` 核对引理 | `psi_sub_theta_le_psi_add_psi_add_psi` 只有三项；`psi_le_const_mul_self` 是 `(log 4 + 4) * x`。按目标文档原来的账归约不成立 |
| 03:2x | 找到替代：`psi_eq_theta_add_sum_theta'`（ψ − θ = Σ θ(x^{1/n})）与 `theta_le_log4_mul_x` | 数学上可行：ψ − θ ≤ log 4·(√x + 3x^{1/3} + 29x^{1/6}) ≤ 1.59 log 4 √x |
| 03:3x | 第一版编译 | 四处小错；另有 `(1 : ℝ) / n` 形式的指数在 `gcongr` / `calc` 处 400 万心跳超时，每次编译 5–10 分钟 |
| 03:4x | 改用 `(n : ℝ)⁻¹` 写法后重编译 | 只剩 `calc` 第一步的 `isDefEq` 超时（根式之积与 `√x` 的定义等价检查）；其余全部通过 |
| 03:48 | 把两处 `calc` 改成 `have` + `rw` | 还有一些实打实的小错（隐式参数、`log_le_log` 的严格正性、两个引理名写错） |
| 03:49 | 重写文件时把结尾写坏（自指的 `have` 和 `sorry`） | **未修复。** 此时 `prover-b` 已报告成功，主 agent 转去独立复核它 |
| 06:58– | 配额重置后继续 | 复核 `prover-b` 的文件：编译通过、公理正确、守卫通过 |

## 这个目录里的文件

- `Cut67bb9d0a.lean`：未完成的版本，以 `sorry` 结尾，**不是证明**，仅作记录。
- `Check.lean`：引理 `#check`。
- `VerifyB.lean`、`verifyB.log`：对 `prover-b` 文件的独立编译与 `#print axioms`。
- `statement.txt`：父题冻结命题（与任务快照逐字节一致）。
- `compile.log`：一次带超时的编译输出。

## 如果要把这条路走完

文件里除结尾以外的部分都已编译通过。需要做的只有结尾：从 `hsub`（ψ − θ ≤ log 4·(159/100)·√x）
和 `hmain`（|θ − x| ≤ 0.94√x + log 4·(159/100)·√x）出发，用
`mul_le_mul_of_nonneg_left hlog4 (by positivity)` 和 `mul_le_mul_of_nonneg_right (by norm_num) hs.le`
做显式的链式合并，避免 `calc` 和 `nlinarith`。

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
| 06:58– | 配额重置后继续 | 复核 `prover-b` 的文件：编译通过、公理正确、守卫通过；核验器 ACCEPTED |
| 07:24 | 修好结尾后用 `scripts/setup/verify_cut.sh` 编译本版本 | **失败**，两处错误（见下）。不再继续 |

## 这个目录里的文件

- `Cut67bb9d0a.lean`：未完成的版本，以 `sorry` 结尾，**不是证明**，仅作记录。
- `Check.lean`：引理 `#check`。
- `VerifyB.lean`、`verifyB.log`：对 `prover-b` 文件的独立编译与 `#print axioms`。
- `statement.txt`：父题冻结命题（与任务快照逐字节一致）。
- `compile.log`：一次带超时的编译输出。

## 07:24 的状态

结尾已重写（不再有 `sorry`）。在项目里用 `lake build` 编译，只剩两处错误：

1. `hdecomp`（把 ψ − θ 写成 Σ θ(x^{1/n})）里，`rw [one_div] at h` 没有把 Mathlib 引理中的指数 `1 / ↑n` 改写成 `↑n⁻¹`，
   随后的 `rw [hdecomp]` 报「Unknown identifier」；报错位置有误导性，没有继续追查。
2. `mul_le_mul_of_nonneg_left hlog4 (by positivity)`：乘数是元变量，`positivity` 证成了 `0 ≤ x`。
   应写成 `mul_le_mul_of_nonneg_left (c := (159 / 100 : ℝ) * √x) hlog4 (by positivity)`。

**所以这个目录里的文件不是证明。** 采用的证明在 `lean/proofs/cut-67bb9d0a/`。

# 核验记录：`L-goldbach-cut-67bb9d0a3905be08e07a997a` 的拆题证明

核验日期 2026-11-29。环境：Lean 4.36.0（`leanprover/lean4:v4.36.0`，便携 elan 安装在 `tools/elan`），
Mathlib 固定在提交 `fc4f59e5`，工作克隆 `lean/gp` 位于协作仓库 `bf8a4825`。
文件：`Cut67bb9d0a.lean`（6056 字节，124 行）。

| # | 核验项 | 命令 / 方法 | 结果 | 证据 |
|---|---|---|---|---|
| 1 | 编译 | `lake env lean -DmaxHeartbeats=4000000 VerifyB.lean`（文件末尾附 `#print axioms`） | 退出码 0，无错误无警告；单独编译约 8 分钟（在项目里 `lake build` 则为 33–48 秒） | `compile_and_axioms.log` |
| 2 | 公理 | `#print axioms Cut67bb9d0a` | `[propext, Classical.choice, Quot.sound]` | `compile_and_axioms.log` |
| 3 | 静态守卫 | 协作仓库 `tools/goldbach.py` 的 `local_check_proof`（经 `scripts/screen/verify_guard.py` 调用） | `GUARD OK` | 本地运行记录 |
| 4 | 冻结命题 | 父题命题文件与任务快照 `catalog/snapshots/task_details/L-goldbach-cut-67bb9d0a3905be08e07a997a.json` 的 `statement` 字节比对 | 120 字节，完全一致 | `parent_statement.txt` |
| 5 | 核验器（第一次，07:11） | `lake build +Conjectures.Cuts.CutGleamTheta67bb9d0a +ResearchSupport.Defs`（3 分 20 秒），随后 `lake env .lake/build/bin/checklemma <模块> parent_statement.txt reduce` | `ACCEPTED (reduce)`；识别出 2 条子前提；公理 `[Quot.sound, propext, Classical.choice]`；内核重新检查定理常量 | `checklemma_build.log`、`checklemma_reduce.log` |
| 6 | 核验器（重跑，07:23） | `bash scripts/setup/verify_cut.sh lean/proofs/cut-67bb9d0a/Cut67bb9d0a.lean lean/proofs/cut-67bb9d0a/parent_statement.txt reduce`（守卫 → 构建 48 秒 → 核验器） | `ACCEPTED (reduce)`，子前提与公理同上；工作克隆保持干净 | `verify_cut_rerun.log` |

核验器打印出的两条子前提：

```
CHILD 1 ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1
CHILD 2 ∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) → |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1
```

子前提 1 与已有任务 `L-goldbach-cut-0591a6f08ab0a403450af054` 的冻结文本逐字相同，
按研究台规则会被认作同一个子题；新增的子题只有子前提 2。

## 说明

- 第 5 项里用的模块名 `Conjectures.Cuts.CutGleamTheta67bb9d0a` 是临时的（核验器要求定理名等于模块名），
  核验后已从工作克隆里删除。正式提交时研究台会分配模块名和文件路径。
- 本地核验复现了协作仓库 Jenkins 流程的主要环节（编译、内核检查、形状检查、守卫），但不是那套流程本身；
  最终裁决以研究台为准。
- **没有执行** `claim` 或 `submit`。

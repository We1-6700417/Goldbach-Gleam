# `prover-b` 进展日志（Lean 形式化：`L-goldbach-cut-67bb9d0a3905be08e07a997a` 的拆题证明）

> 追加写。工作目录 `lean/scratch/prover-b/`；尝试记录（含走不通的路）在该目录的 `NOTES.md`。
> 与主 agent 并行、互不参考：没有读 `lean/scratch/prover-a/`，也没有读 `agent-prover-a.md`。

## 进展

| 时间 | 事项 | 结果 |
|---|---|---|
| 11-29 03:1x | 读 README / environment / dispatch / 目标文档、参考拆题 `Cut6572343416ef8333dfbf78a2` | 任务给的路径 `/d/math/Goldbach/...` 用 Read 工具读不到，要写成 `D:/math/Goldbach/...`；命令行里 `/d/...` 正常 |
| 11-29 03:1x | 用 `#check` 核对引理 | **两处与任务说明不符**：`psi_sub_theta_le_psi_add_psi_add_psi` 只有三项（2、3、5）；`psi_le_const_mul_self` 是 `(log 4 + 4) * x`，不是 `log 4 * x`。按说明的账是 `0.94 + 6.13 > 3.9252`，**原路线不成立** |
| 11-29 03:2x | 在 Mathlib `NumberTheory/Chebyshev.lean` 里找替代 | 找到 `Chebyshev.psi_le`（`ψ x ≤ log 4 * x + 2√x * log x`），主项是 `log 4 · x`，修正项带 log，量级够小 |
| 11-29 03:2x | 测 `ring` / `norm_num` / `nlinarith` 对 `(n : ℝ)⁻¹` 指数的处理 | 都能当数值系数处理，路线可行 |
| 11-29 03:2x | 第一版完整证明 | 6 个错误，都是小问题（`log_rpow` 参数、`Real.log_pow` 需显式应用、`mul_one`），外加最后一步 `linarith` 失败 |
| 11-29 03:3x | 排查 `linarith` 失败 | 抽象原子版本能过 → 是原子不一致：`ψ (x ^ 2⁻¹)` 与 `ψ √x` 是两个原子。把 `hψ2` 的陈述改成 `ψ √x` 即可 |
| 11-29 03:3x | **编译通过**：零错误、零警告 | 一次约 45 秒 |
| 11-29 03:3x | `#print axioms`（单独临时文件） | `[propext, Classical.choice, Quot.sound]` |
| 11-29 03:3x | 读核验器 `CheckLemma.lean` 的 `reduceShape` | 形状要求（2–4 条闭命题、结论与冻结文本结构相等、模块只含该定理）与文件一致 |
| 11-29 03:36 | 尝试把三个 `hψ` 块通用化（`Variant2.lean`） | **放弃**：Nat.cast 与 OfNat 形式的数字 `rw` 匹配不到，`norm_num at h` 又过度规范化；行数也不省。详见 `NOTES.md` 第 4 节第 8 条 |
| 11-29 03:38 | 主文件定稿（把 `h6/h4/h3` 的陈述统一成 OfNat 形式，纯展示性修改） | 重新编译零错误零警告，公理不变 |
| 11-29 03:4x | 静态守卫自查 + 冻结文本 `diff` + 枚举模块常量 | 禁用词全部 0 次；`theorem`、`import` 各 1 次；陈述逐字节一致；模块只声明 `Cut67bb9d0a` 一个常量 |

## 结论

**成功。** 交付物：

- `lean/scratch/prover-b/Cut67bb9d0a.lean`：124 行（证明脚本 112 行，非空非注释 98 行）
- `lean/scratch/prover-b/NOTES.md`：数值账本与死路记录

## 给主 agent 的两点提醒

1. 任务说明（以及 `docs/target/explicit-theta-bound.md` 第 3 节）里对 `psi_le_const_mul_self` 的描述
   有误：Mathlib 给的是 `(log 4 + 4) * x`。目标文档的归约一段建议改写成用 `Chebyshev.psi_le`，
   否则照着文档写会卡在常数不够上。
2. 核验器要求定理名等于模块名；本文件按任务要求叫 `Cut67bb9d0a`，放进分配模块时改一下名字即可。

# 任务分派与路线决定（主 agent 维护）

## 2026-11-29 03:50 — 第一波

**总目标**：在 Goldbach 研究台上选一条相对简单、结果优美的命题，给出本地核验通过的 Lean 证明
（允许拆题），等待仓库所有者验证后再提交到协作仓库。

**当前主攻**：`L-goldbach-cut-67bb9d0a3905be08e07a997a`（θ 的显式误差界，见 `docs/target/explicit-theta-bound.md`），
拆成「ψ 误差界（已有任务）+ `[30000, 10⁶]` 上的直接验证」。主 agent 自己写 Lean 证明。

### 分工

| 代号 | 方向 | 可写目录 | 交付物 |
|---|---|---|---|
| `lit` | 文献：显式 Chebyshev / Mertens 定理的原始论文与精确陈述 | `papers/`、`scripts/fetch/`、`docs/findings/lit-*.md` | `papers/references.bib`、每篇论文一页笔记 |
| `theta-num` | 数值：θ、ψ 的偏差在 `[30000, 10⁹]` 上的分布与极值 | `scripts/compute/`、`docs/findings/theta-num-*.md` | 脚本 + 结果表 |
| `mertens` | 数学分析：Mertens 中段命题的证明路线（为何粗糙估计差 4 个量级） | `docs/findings/mertens-*.md`、`scripts/compute/mertens_*.py` | 一页分析 |
| `monitor` | 长期：轮询研究台新任务，筛出「表面吓人实际平凡」的题 | `docs/blackboard/agent-monitor.md`、`catalog/snapshots/monitor/` | 候选清单 |

### 已定的结论（避免重复）

- 上一轮已对 394 条可领取任务做过定理库序列比对（58 条高相似）和逐对 diff：全部是同胞变体或互补区间，
  没有能直接引用现成定理推出的题。见 `catalog/screening/`。
- Mertens 中段命题（`L-goldbach-mertens-mid-range-bjv16`）在 `(e¹⁰, 10⁹]` 上数值成立，但下界常数
  `2.964e-6/log x` 比 √x 量级的 θ 误差能给出的任何估计小约 4 个数量级，粗糙的 Abel/尾部估计不可能证明它。
- 已核验的拆题 `Conjectures.Cuts.Cut6572343416ef8333dfbf78a2` 展示了从 `|ψ−x| ≤ 0.94√x` 推出
  `θ(x) ≤ x` 的标准转移（`ψ − θ ≈ √x` 超过了 ψ 误差）。新拆题都应复用这一技巧。

## 2026-11-29 07:15 — 结果

四个子 agent 都在 03:49 因 5 小时使用配额用尽而中断（配额 06:51 重置），没有一个是正常结束的。中断前的产出：

| 代号 | 产出 | 位置 |
|---|---|---|
| `prover-b` | **完整的 Lean 证明**，编译通过、公理正确；数值账本与死路记录 | `lean/scratch/prover-b/` |
| `theta-num` | θ、ψ 偏差的脚本与到 10⁸ 的结果（10⁹ 那次被中断） | `scripts/compute/theta_psi_profile.py`、`docs/findings/theta-num-profile.md` |
| `lit` | 22 篇原文、14 份带页码的笔记；没有写出综合页 | `papers/`；综合页由主 agent 根据其日志补写 |
| `mertens` | 无交付；分析由主 agent 自己完成 | `docs/findings/mertens-midrange-analysis.md` |

**主攻路线的决定**：改做 `L-goldbach-cut-67bb9d0a3905be08e07a997a`（θ 的显式误差界）的拆题，
因为 Mertens 中段命题的小常数来自直接计算（BJV 引理 16），无法用简单前提拆出。

**07:30 的更正**：`cut-67bb9d0a` 在选题前（约 02:14）就已被研究台关闭，因为父题被直接证明。
选题时用的是旧快照，没有重查状态。随后对仍然开放的 `cut-a2d150b7`（Mertens 下界的分段衔接）做了
一个衔接型拆题，核验器 ACCEPTED，见 `lean/proofs/cut-a2d150b7/`。

**并行尝试的效果**：主 agent 与 `prover-b` 互不参考地写同一个证明；`prover-b` 先成功，
主 agent 的版本未完成（`lean/scratch/prover-a/NOTES.md`）。主 agent 随后独立重编译并核对了 `prover-b` 的文件。

### 协作方式的回顾

- 黑板（本目录）起了作用：三个 agent 都读了它，两个独立发现了目标文档里 Mathlib 常数的错误并写在各自的日志里。
- 子 agent 之间不能直接通信，也没有互相读对方的日志（`prover-b` 的任务要求它不读 `prover-a`）。
- 最大的问题是配额：四个 agent 同时跑，在 16 分钟内耗尽了配额。下次应当串行或减到一两个。
- 长时间运行的任务（10⁹ 的数值扫描）要能从中断处续跑；这次没有。

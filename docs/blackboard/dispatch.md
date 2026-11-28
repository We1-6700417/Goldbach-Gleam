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

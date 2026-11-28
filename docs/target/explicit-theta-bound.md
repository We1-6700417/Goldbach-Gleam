# 状态：θ(x) 的显式误差界（30000 ≤ x ≤ 10¹⁰）

> 研究台任务 `L-goldbach-cut-67bb9d0a3905be08e07a997a`
> **状态：拆题证明已通过本地核验（核验器 ACCEPTED）；但该任务已于夜里被研究台关闭，无法提交。尚未提交。**
> 核验记录见 `docs/findings/lean-cut-67bb9d0a.md` 与 `lean/proofs/cut-67bb9d0a/verification.md`。

## 1. 命题

> **任务状态（2026-11-29 07:30）：已关闭。** 父题 `L-goldbach-rh-schoenfeld-pi-assembly` 已被直接证明，
> 它下面的拆题全部被取代，本任务停止领取。下文的阐述与证明作为独立结果保留。

研究台上冻结的 Lean 命题（`lean/proofs/cut-67bb9d0a/parent_statement.txt`）：

```lean
∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
  |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1
```

用自然语言说：对区间 `[30000, 10¹⁰]` 里的每个实数 `x`，切比雪夫函数
`θ(x) = Σ_{p ≤ x} log p`（对不超过 `x` 的素数求和）与 `x` 的距离不超过 `3.9252 · √x`。

它是任务 `L-goldbach-rh-schoenfeld-pi-assembly`（Schoenfeld 1976 的素数计数界）拆出来的子前提，
属于研究台的「显式筛法解析输入」方向。选择它的时候无人在途认领，也没有任何拆题。

## 2. 为什么选它

- **陈述简单**：一行，没有嵌套定义。研究台上大多数任务有一千多字符。
- **结论优美**：素数定理告诉我们 `θ(x) ~ x`，这个命题给出的是一个完全显式的偏差上界，
  偏差与 `√x` 同阶——这正是黎曼猜想预言的阶（在 RH 下 `|θ(x) − x| ≪ √x log²x`）。
- **已知为真**：Büthe（arXiv:1511.02032，定理 2）证明了对 1423 ≤ x ≤ 10¹⁹ 有 x − θ(x) ≤ 1.95√x，
  Platt–Trudgian 与 BKLNW 验证了 θ(x) < x；两者合起来给出 |θ(x) − x| ≤ 1.95√x，比命题的常数小一半以上。
  数值上，`[30000, 10⁸]` 上 max |θ(x) − x|/√x = 1.833。
- **常数 3.9252 不是文献常数**：它来自研究台 PR #5033，是拆题者自选的充分常数（见 `lit-explicit-chebyshev-mertens.md`）。
- **可以拆成两块真正的输入**，归约只用到 Mathlib 里现成的引理。

## 3. 拆题：把命题归约为两条输入

### 前提 T₁（研究台上已有的任务，原文复用）

`L-goldbach-cut-0591a6f08ab0a403450af054`：

```lean
∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
  |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1
```

即 Büthe 型的 ψ 误差界：`[10⁶, 10¹⁰]` 上 `|ψ(x) − x| ≤ 0.94 √x`，其中 `ψ(x) = Σ_{p^k ≤ x} log p`。

### 前提 T₂（新子题）

```lean
∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) →
  |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1
```

同一结论在短区间 `[30000, 10⁶]` 上的情形。这是一个有限范围的命题，可以由直接计算验证
（`[30000, 10⁶]` 只有 78498 个素数以下；数值检查无违反）。

### 归约：T₁ ∧ T₂ ⟹ 目标命题

设 `x ∈ [30000, 10¹⁰]`。

- 若 `x ≤ 10⁶`：直接就是 T₂。
- 若 `x ∈ [10⁶, 10¹⁰]`：由 T₁，`|ψ(x) − x| ≤ 0.94 √x`。又 `θ(x) ≤ ψ(x)`，所以

  `|θ(x) − x| ≤ |ψ(x) − x| + (ψ(x) − θ(x))`。

  差 `ψ − θ` 是真素数幂（平方、立方……）的贡献。Mathlib 的分解给出
  `ψ(x) − θ(x) ≤ ψ(√x) + ψ(x^{1/3}) + ψ(x^{1/5})`，而初等 Chebyshev 界是
  `ψ(t) ≤ log 4 · t + 2√t · log t`（`Chebyshev.psi_le`，t ≥ 1）。
  在 `x ≥ 10⁶` 上，`x^{1/3} ≤ 0.1√x`，`x^{1/4}`、`x^{1/5} ≤ 0.04√x`，`x^{1/6}`、`x^{1/10} ≤ 0.01√x`，
  所以

  `ψ(x) − θ(x) ≤ (1.387·0.14 + 23.1·0.04 + 15.4·0.01 + 9.24·0.01)·√x ≈ 1.365·√x`。

  合计 `|θ(x) − x| ≤ (0.94 + 1.365)·√x < 3.9252·√x`；证明里把中间界放宽到 `2.76·√x`。∎

归约本身不含新的解析内容：它只是「从 ψ 的误差界去掉素数幂修正」这一步标准操作。
仓库里已有先例——已核验的拆题 `Conjectures.Cuts.Cut6572343416ef8333dfbf78a2`
用同样的 Mathlib 引理从 ψ 误差推出了 θ 的单侧信息。

## 4. Lean 证明

见 `lean/proofs/cut-67bb9d0a/Cut67bb9d0a.lean`。拆题文件只能含一个 `theorem`（核验器
`checklemma … reduce` 的要求），所有步骤都写在证明内部；只导入 `Mathlib`。

## 5. 验证方式与状态

| 步骤 | 状态 |
|---|---|
| `lake env lean` 在锁定的 Lean 4.36.0 + Mathlib 下编译 | 通过，零错误零警告 |
| `#print axioms` | 只有 `propext`、`Classical.choice`、`Quot.sound` |
| 研究台静态守卫（`tools/goldbach.py` 的 `local_check_proof`） | 通过 |
| 父题命题与研究台冻结文本逐字节比对 | 一致 |
| 核验器 `checklemma … reduce` | 结果见 `lean/proofs/cut-67bb9d0a/verification.md` |
| `claim` / `submit` | **未执行**；任务已关闭，目前无法提交 |

## 6. 相关文件

- 证明与核验记录：`lean/proofs/cut-67bb9d0a/`
- 证明的数学内容、Lean 上的教训：`docs/findings/lean-cut-67bb9d0a.md`
- 数值验证：`scripts/compute/theta_psi_profile.py`，结果 `docs/findings/theta-num-profile.md`
- 文献：`docs/findings/lit-explicit-chebyshev-mertens.md`，`papers/references.bib`，`papers/notes/`

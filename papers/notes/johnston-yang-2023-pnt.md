# Johnston–Yang 2023 — Some explicit estimates for the error term in the prime number theorem

| 项 | 内容 |
|---|---|
| 作者 | Daniel R. Johnston, Andrew Yang |
| 出处 | *J. Math. Anal. Appl.* **527** (2023), no. 2, Art. 127460. DOI `10.1016/j.jmaa.2023.127460`（Crossref 已核） |
| 预印本 | arXiv:2204.01980**v2**（2022-04-20） |
| 本地文件 | `papers/pdf/2204.01980/2204.01980.pdf`（22 页）；文本 `papers/text/2204.01980/` |
| 页码 | PDF 页码 = 版面页码 |
| 证据等级 | **原文** |
| 关联问题 | Q1/Q2 背景（大 x）；**Q3 的更正**：不存在「Johnston–Yang《Explicit Mertens theorems for number fields》」这篇论文 |

## 1. 更正

任务说明里的候选文献「D. R. Johnston & C. Yang, *Explicit Mertens theorems for number fields*（arXiv:2307.01546?）」查无此文：
- arXiv:2307.01546 是一篇语音反欺骗论文（Wang–Nishizaki–Li, *Pretraining Conformer with ASR or ASV for Anti-Spoofing Countermeasure*）；
- arXiv 与 Crossref 上 Johnston–Yang 合著的数学论文只有本文（arXiv:2204.01980），内容是素数计数函数误差项，**没有任何 Mertens 和的结论**（全文检索「Mertens」「reciprocals」无结果）；
- 题名相近的是 **Garcia–Lee**，*Unconditional explicit Mertens' theorems for number fields and Dedekind zeta residue bounds*（arXiv:2007.10313，Ramanujan J. 57 (2022)）与 *Explicit Mertens' Theorems for Number Fields*（arXiv:2006.03337，GRH 版），见 `notes/garcia-lee-2022-mertens-fields.md`。

## 2. 精确陈述（原文）

- **定理 1.1（p.2）**：对所有 x ≥ 2，`|ψ(x) − x| ≤ 9.39·x·(log x)^{1.515}·exp(−0.8274·√log x)`；更一般地，对表 1 中相应的 X, A, B, C, ε₀，`|ψ(x) − x| ≤ A·x·(log x)^B·exp(−C√log x)` 与 `|ψ(x) − x| ≤ ε₀·x` 对所有 log x ≥ X。
- **推论 1.2（p.2）**：对表 1 中相应的 X, A, B, C，`|θ(x) − x| ≤ A₁·x·(log x)^B·exp(−C√log x)`，log x ≥ X，其中 A₁ = A + 0.01。证明见 §4（「standard procedures」）。
- **推论 1.3**：x ≥ 2 时 |π(x) − li(x)| ≤ 9.59·x·(log x)^{0.515}·exp(−0.8274√log x)。
- **定理 1.4（p.2）**（Vinogradov–Korobov 型，x ≥ 23）：|ψ(x) − x| ≤ 0.026x(log x)^{1.801}·exp(−0.1853 log^{3/5}x (log log x)^{−1/5})；θ：0.027；π：0.028x(log x)^{0.801}…。原文注明 (1.3)–(1.6) 在 exp(59) ≤ x ≤ exp(2.8·10¹⁰) 内更好。
- **定理 1.5**：Ramanujan 不等式 π₂(x) < e^x log x/π(x/e) 对 x ≥ exp(3361) 成立。
- 表 1（p.3）摘录：X = log 2 → (9.39, 1.515, 0.8274, 23.17)；3000 → (8.86, 1.514, 0.8288, 3.14·10⁻¹⁴)；10⁴ → (6.72, 1.508, 0.8369, 3.27·10⁻³⁰)；10⁶ → (38.57, 1.502, 1.0318, 3.12·10⁻⁴³⁸)。

## 3. 方法与备注（原文）

- 显式零-free 区域与零密度估计（摘要）；大 x 时用 Ford 的显式 Vinogradov–Korobov 区域。
- §1.4（p.3）：与 FKS 的关系；并说明 Kadiri 与 Hiary 指出此前用到的 Hiary [Hia16] 结果不可靠（源于 Cheng–Graham 的错误），已用稍差的结果替换。

## 4. 对我们的含义

- 【原文】全部为 x ≥ 2 起生效的 x·exp(−c√log x) 型界；在 [30000, 10¹⁰] 上，例如 X = log 2 一行给出的 |θ(x) − x|/x ≤ 9.40(log x)^{1.515} e^{−0.8274√log x}，在 x = 10¹⁰ 处约 0.063×…（折成 √x 系数远大于 3.9252，见 findings 的核算），对目标无用。
- 【推断】它与 FKS 2023、PT 2021 同属「大 x」一族；对小范围唯一有效的仍是 Büthe 2018。

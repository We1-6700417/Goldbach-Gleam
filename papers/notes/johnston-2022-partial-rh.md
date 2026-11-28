# Johnston 2022 — Improving bounds on prime counting functions by partial verification of the Riemann hypothesis

| 项 | 内容 |
|---|---|
| 作者 | Daniel R. Johnston |
| 出处 | *Ramanujan J.* **59** (2022), no. 4, 1307–1321. DOI `10.1007/s11139-022-00616-x`（Crossref 已核） |
| 预印本 | arXiv:2109.02249**v2**（2022-06-14） |
| 本地文件 | `papers/pdf/2109.02249/2109.02249.pdf`（12 页）；文本 `papers/text/2109.02249/` |
| 页码 | PDF 页码 = 版面页码 |
| 证据等级 | **原文** |
| 关联问题 | Q1 的「已验证 RH」界；父任务的 hlarge 前提在大 x 的来源 |

## 1. 精确陈述（原文）

本文的计数函数取**归一化**定义（2.1，p.2：x 为整数时末项权 1/2）；原文注明主结果（定理 3.2、4.1）对未归一化的通常定义也成立。

- (1.1)/(1.2)（p.1）：|π(x) − li(x)| < √x log x/(8π) 对 2657 ≤ x ≤ 1.101·10²⁶ 成立，条件是 x ≥ 2657 且 `9.06/(log log x)·√(x/log x) ≤ T`，T 为 RH 已验证的高度；取 Platt–Trudgian 的 T = 3·10¹²。改进 Büthe 的条件 4.92√(x/log x) ≤ T（后者给出 x ≤ 2.169·10²⁵）。
- **命题 3.1（p.3）**（由 Büthe [Büt16, Thm 2] 与 PT 的计算直接得到）：
  ```
  |ψ(x) − x| < (√x/(8π))·log²x,            59 ≤ x ≤ 2.169·10²⁵,
  |θ(x) − x| < (√x/(8π))·log²x,            599 ≤ x ≤ 2.169·10²⁵,
  |ψ(x) − x| < (√x/(8π))·log x·(log x − 3), 5000 ≤ x ≤ 2.169·10²⁵,   (3.1)
  |θ(x) − x| < (√x/(8π))·log x·(log x − 2), 5000 ≤ x ≤ 2.169·10²⁵,   (3.2)
  |Π(x) − li(x)| < (√x/(8π))·log x,        59 ≤ x ≤ 2.169·10²⁵,
  |π(x) − li(x)| < (√x/(8π))·log x,        2657 ≤ x ≤ 2.169·10²⁵.
  ```
  证明：「The 2.169·10²⁵ comes from substituting T = 3·10¹² into [Büt16, Theorem 2]. Note that (3.1) and (3.2) do not appear in the statement of Büthe's theorem but are established as intermediary steps in the proof.」
- **定理 3.2（p.4）** 设 T > 0 且 RH 对 0 < ℑρ ≤ T 成立，则在条件 (9.06/(log log x))√(x/log x) ≤ T 下：(3.3)–(3.6) 与上同形（ψ：x ≥ 59；θ：x ≥ 599；Π：x ≥ 59；π：x ≥ 2657）。
- 定理 4.1（p.2 提及）：较弱的界 |π(x) − li(x)| < √x/log x 对 2 ≤ x ≤ 2.165·10³⁰ 成立。

## 2. 方法（原文）

沿 Büthe 2016 的路线（ψ_{c,ε}、Logan 函数核、Weil–Barner 显式公式 (2.2)：x − ψ_{c,ε}(x) = Σ_ρ a_{c,ε}(ρ) x^ρ/ρ + Θ(2)），加上迭代论证与若干优化：先证 (3.8) |ψ(x) − x| < (√x/(8π)) log x (log x − C)，x > A = 2.169·10²⁵，C = 2.44；把零点和按 |ℑρ| 与 c/ε 的关系分成三部分；引理 2.2（Büthe 的 Σ 1/|ℑρ| ≤ (1/(2π)) log²(t₂/2π)，t₂ ≥ 5000；Brent–Platt–Trudgian 推广到 t₂ ≥ 4πe）、引理 2.3、2.4。

## 3. 对我们的含义

- 【原文】「已验证 RH」下的界里，θ 的最好形状是 (3.2)：√x·log x·(log x − 2)/(8π)，范围 5000 ≤ x ≤ 2.169·10²⁵。BFKNW（arXiv:2608.01498）(182) 把它写成 599 ≤ x ≤ exp(60.8)。
- 【推断，脚本核算】在 [30000, 10¹⁰] 上它折成 √x 系数 3.41（x = 30000）到 19.26（x = 10¹⁰），**不能**用来证 |θ(x) − x| ≤ 3.9252√x。父任务把它只用在 x ≥ 10¹⁰ 的大区段，那里 √x·log²x/(8π) 与 √x log x/(8π)（目标）相比已经足够小。

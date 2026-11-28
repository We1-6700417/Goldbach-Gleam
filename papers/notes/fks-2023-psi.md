# FKS 2023 — Sharper bounds for the Chebyshev function ψ(x)

| 项 | 内容 |
|---|---|
| 作者 | Andrew Fiori, Habiba Kadiri, Joshua Swidinsky |
| 出处 | *J. Math. Anal. Appl.* **527** (2023), no. 2, Art. 127426. DOI `10.1016/j.jmaa.2023.127426`（Crossref 已核） |
| 预印本 | arXiv:2204.02588**v3**（2023-05-17） |
| 本地文件 | `papers/pdf/2204.02588/2204.02588.pdf`（26 页）；文本 `papers/text/2204.02588/` |
| 页码 | PDF 页码 = 版面页码 |
| 证据等级 | **原文** |
| 关联问题 | Q2 的背景（ψ 的大 x 界）；Q3 的零密度技术 |

## 1. 精确陈述（原文）

记 E_ψ(x) = |ψ(x) − x|/x。

- **推论 1.4（p.2）**：`for all x > 2, E_ψ(x) < 9.22022·(log x)^{3/2}·exp(−0.8476836·√log x).`
- **定理 1.1（p.2）**：对任意 log x₀ > 1000 及参数 0.9 < σ₂ < 1、2 ≤ c ≤ 30、N, K ≥ 1，公式 ε(x₀) := ε(x₀,σ₂,c,N,K)（(4.1)）给出 E_ψ(x) ≤ ε(x₀) 对所有 x ≥ x₀；数值在表 5。例：x₀ = e^{3000} 时 ε = 4.9678·10⁻¹⁵（PT 2021 为 4.51·10⁻¹³）。
- **定理 1.2（p.2）**：设 R ≤ 5.573412 使 ζ(s) 在 Re s ≥ 1 − 1/(R log Im s)、Im s ≥ 3 无零点，则 log x₀ > 1000 时 E_ψ(x) ≤ A(x₀)(log x/R)^{3/2}·exp(−2√(log x/R))，x ≥ x₀；取 R = 5.5666305。
- 注记 1.3（p.2）：Mossinghoff–Trudgian–Yang [22] 已宣布 R = 5.558691，表中未反映。
- 注记 1.5(4)（p.3）：证明 B = 3/2、C = 2 对一切 x₀ 可取（此前 x₀ = e^{10000} 时为 B = 1.51、C = 1.94）；A 从 535.4 降到 176.3（直接）/ 121.2（间接）。
- p.4：与 Johnston–Yang [17] 的比较（如 x ≥ exp(3000)：8.86·(log x)^{1.514} exp(−0.8288√log x)）。

## 2. 方法与警告（原文）

- Pintz 型论证的精细化：把零点按实部与高度分成更多区域，大量使用计算（p.1）；基于 Cully-Hugill–Johnston [5, Thm 1.2] 的显式 Riemann–von Mangoldt 公式（p.4）。
- **注记 1.5(2)（p.3）**：Hiary 的次凸界 |ζ(1/2+it)| ≤ a₁ t^{1/6} log t 的 a₁ = 0.63 依赖 Cheng–Graham 的一个有误的显式 van der Corput 二阶导数检验；更正后 a₁ = 0.77（Hiary–Patel–Yang 又宣布 0.618）。「Because the value 0.63 was used in [18, Theorem 1.1], the error would render many results concerning the prime number theorem unreliable (for instance [36, 28, 30, 5]).」本文用 0.77。
- 脚注 1（p.2）：BKLNW 关于 θ(x) 的界「are actually also valid for ψ(x) as the difference between both is taken care of by the rounding up」。
- p.2：按 [2, Appendix A3]，x₀ ≤ e^{2313} 时用 Büthe 方法得到的 ε₀ 比 PT 的更小。

## 3. 对我们的含义

- 【原文】本文的改进全在 x ≥ e^{1000} 的大范围，对 [10⁶, 10¹⁰] 上的 √x 型 ψ 界没有贡献；小范围的最好结果仍是 Büthe 2018。
- 【推断】BFKNW 的命题 12（ψ − θ 的界）与 J_m 估计直接依赖本文的方法；本文也是 BKLNW 之后 ψ 界的「当前最佳」来源之一。

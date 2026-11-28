# BFKNW 2026 — Bounds for Mertens Sums

| 项 | 内容 |
|---|---|
| 作者 | Samuel **B**roadbent, Andrew **F**iori, Habiba **K**adiri, Nathan **N**g, Kirsten **W**ilk |
| 出处 | 预印本 arXiv:2608.01498**v1**（2026-08-02；「37 pages, 19 pages tables」），尚未见期刊信息 |
| 本地文件 | `papers/pdf/2608.01498/2608.01498.pdf`（56 页）；文本 `papers/text/2608.01498/` |
| 页码 | PDF 页码 = 版面页码 |
| 证据等级 | **原文**（预印本 v1，数值未经独立核验） |
| 关联问题 | **Q3**（最新的显式 Mertens 第二定理；证明路线） |

记号：λ(x) = Σ_{p≤x} 1/p；Υ(x) = Σ_{p≤x} log p/p；ψ̃(x) = Σ_{n≤x} Λ(n)/n；M = 0.26149721284764…（Meissel–Mertens 常数，(5)，p.1）；M′ = 1.33258227573322…。

## 1. 精确陈述（原文）

**输入（定理 1，p.2–3）**：(i) 指数型：x ≥ x₀ ≥ 2 时 |ψ(x) − x|/x ≤ A_ψ(x₀)(log x)^B exp(−C√log x)，|θ(x) − x|/x ≤ A_θ(x₀)(log x)^B exp(−C√log x)，B = 3/2，C = 2/√R；A_ψ(2) = A_θ(2) = 9.22022，R = 5.56663052（脚注：[22] 发表后 R 改进为 5.558691）。(ii) 对数型：|ψ(x) − x|/x ≤ η̃_ℓ(x₀)/(log x)^ℓ，|θ(x) − x|/x ≤ η_ℓ(x₀)/(log x)^ℓ（表 2、3）。

**定理 2（λ(x) 的界，p.3）**
- (i) x ≥ x₀ ≥ 2：`|λ(x) − log log x − M| ≤ A_λ(x₀)·(log x)^{1/2}·exp(−C√log x)`，A_λ(2) = 9.2203，A_λ(x₀) = A_θ(x₀) + A″(x₀)·exp(−C(√2 − 1)√log x₀)（(74)）。
- (ii) ℓ ≥ 1：`|λ(x) − log log x − M| ≤ A_ℓ(x₀)/(log x)^ℓ`，A_ℓ(x₀) = η_{ℓ−1}(x₀) + δ_ℓ(x₀) + κ_ℓ(x₀)（(16)）；数值在表 4（p.41）与表 16。

**(23)（p.4）**：`|λ(x) − log log x − M| ≤ 9.2203·(log x)^{1/2}·exp(−0.8746√log x)  for all x ≥ 2.`
（注意：(23) 里的 0.8746 与 (11) 定义的 C = 0.84768… 不一致，预印本内部未统一；引用时请以 (11) 的定义自行核算。）

**定理 3、4（p.3–4）**：Υ(x)、ψ̃(x) 的同类界，例如 |Υ(x) − log x + M′| ≤ B_ℓ(x₀)/(log x)^ℓ，|ψ̃(x) − log x + γ| ≤ C_ℓ(x₀)/(log x)^ℓ。
**定理 5、6（p.6）**：Mertens 积分的界，由定理 2 取对数、Taylor 展开得到：e^{−γ}/log x·(1 − A_ℓ(x₀)/(log x)^ℓ) ≤ ∏_{p≤x}(1 − 1/p) ≤ e^{−γ}/log x·(1 + A′_ℓ(x₀)/(log x)^ℓ)。

**被引用的他人结果（原文）**
- (22)（Vanlalngaia 2017）：|λ(x) − log log x − M| ≤ 1.1·(log x)^{−3/4}·exp(−0.4183√log x)，x ≥ e^{4635}。
- (24)（Vanlalngaia）：|ψ̃(x) − log x − γ| ≤ 1.042·(log x)^{1/4}·exp(−0.4238√log x)，x ≥ e^{2266}。
- (39)（Schoenfeld，RH 下 [33, Corollary 2, p. 340]）：`λ(x) = log log x + M + O*((3 log x + 4)/(8π x^{1/2}))  for all x ≥ 13.5.`
- (25)（Chirre–Helfgott）：|ψ(x) − x| ≤ (π/(3·10¹²))·x + 113.67√x，x ≥ 1。
- (182)（p.36）：599 ≤ x ≤ exp(60.8) 时 |θ(x) − x|/x ≤ log²x/(8π√x)（Büthe 首证，Johnston [15, Prop. 3.1] 更新范围）。
- 历史对照表 (41)（p.9）：|λ(x) − log log x − M| ≤ A_ℓ/(log x)^ℓ + Ã_{ℓ+1}/(log x)^{ℓ+1}——RS 1962：ℓ = 2，A = 0.5（x₀ = 286），A = 1（x₀ = 1）；Dusart 1999：ℓ = 2，A = 1/10⁴（x₀ = 15,037,2…）；Vanlalngaia 2017：ℓ = 3，4（x₀ = 2）、2.3（1000）、1（24,284）、0.21（e^{4635}）；Dusart 2018：ℓ = 3，0.2（2,278,383）；Axler 2018：ℓ = 3，1/20 + 3/(16 log(46,909,074))。
- 本文的值（p.9）：ℓ = 3：3.69（x₀ = 2）、2.246529865782…（1000）、0.999440022051…（24,284）、1.087·10⁻¹¹（e^{4500}）、0.199916579111…（2,278,383）、0.0606100924826604…（46,909,074）。

**表 4 摘录（p.41；|λ(x) − log log x − M| ≤ A_ℓ(x₀)/(log x)^ℓ，x ≥ x₀）**

| log x₀ | A₁ | A₂ | A₃ | A₄ |
|---|---|---|---|---|
| 20 | 1.8928·10⁻⁴ | 3.7966·10⁻³ | 7.6155·10⁻² | 1.5277 |
| 25 | 1.5302·10⁻⁵ | 3.8345·10⁻⁴ | 9.6091·10⁻³ | 0.24081 |
| 30 | 1.2469·10⁻⁶ | 3.7480·10⁻⁵ | 1.1267·10⁻³ | 3.3868·10⁻² |
| 50 | 1.1626·10⁻⁹ | 5.8187·10⁻⁸ | 6.8125·10⁻⁶ | 1.3976·10⁻² |

**表 15、16（p.52–53）**：对 e^{b₁} ≤ x ≤ e^{b₂}（b 到 29.8 ≈ 10^{12.9}）给出数值型双侧界：
表 15：m_k x/(log x)^k < x − θ(x) < M_k x/(log x)^k，「Note in the given range x − θ(x) is always positive」；
表 16：m_k/(log x)^k < log log x + M − λ(x) < M_k/(log x)^k，「the term is always negative」（即 λ(x) > log log x + M）。
例：b ∈ [10, 11]：(m₁, M₁) = (−1.09·10⁻², −1.71·10⁻³)；[27, 28]：(−2.13·10⁻⁶, −3.01·10⁻⁷)；[29, 29.8]：(−7.34·10⁻⁷, −1.32·10⁻⁷)。

**注记 3（p.5）**：「In Dusart's article [10] there are a number of results on Mertens sums and products. … there was a mistake in [10] which affects various results on ψ(x) including Theorems 3.2, 3.3 and Table 1 of that article. Consequently, the proof of all corollaries on Mertens sums and products given in [10] are not valid. Despite this many authors have continued to use the results in [10]. In this article we have recovered all of Dusart's stated results on Mertens sums and products.」（[10] = Dusart, Math. Comp. 85 (2016) 875–888。）

## 2. 证明路线（原文，p.6–13）

1. **Abel 型恒等式**（(34)，p.7；即 RS 1962 的 (4.13)(4.15)，第 73–74 页）：
   `λ(x) = log log x + M + (θ(x) − x)/(x log x) − ∫_x^∞ (1 + log t)/(t² log²t)·(θ(t) − t) dt.`
   改写为 (54)：把尾积分拆成对 ψ(t) − t 与对 ψ(t) − θ(t) 的两项。
2. **第一项尾积分的显式公式**（命题 13(i)，p.12；「Riemann–Guinand 型」，作者称未见于此前的文献）：
   `∫_x^∞ (log t + 1)/(t² (log t)²) (ψ(t) − t) dt = ((log x + 1)/(log x)²) Σ_ρ x^{ρ−1}/(ρ(ρ−1)) + Σ_ρ (1/ρ)Γ(−1, −(ρ−1) log x) − 2 Σ_ρ ((ρ−1)/ρ) Γ(−2, −(ρ−1) log x) − log 2π/(x log x) − ½κ(x)`，
   κ(x) 由 (56) 给出。由此得不等式 (57)：|∫| ≤ ((log x + 1)/log²x) J₁(x) + ((log x + 4)/log³x) J₂(x) + 2.15/(x log x)，其中 J_m(x) = Σ_ρ x^{β−1}/|γ|^{m+1}（(29)）。这一步的思路来自 Ramaré [29]（对 ψ̃）与 Vanlalngaia [34]（对 λ）。
3. **第二项**（引理 14，p.13）：用命题 12 的 ψ(x) − θ(x) < 1.00000002(x^{1/2} + x^{1/3} + x^{1/5}) + 0.94(x^{1/4} + x^{1/6} + x^{1/10})（x ≥ 2；由 FKS [13, Prop. 17] 的证明推出，其中的 0.94 来自 Büthe）逐项积分。
4. **合成**（命题 15，p.13）：`|λ(x) − log log x − M| ≤ |θ(x) − x|/(x log x) + E₂(x) + E₃(x)`，E₂ 由 J₁、J₂ 组成 (60)，E₃(x) = ((log x + 1)/log²x)(η′₁ r₁(x) + η′₂ r₂(x)) + 2.18/(x log x)，η′₁ = 1.00000002，η′₂ = 0.94，r₁(x) = 2x^{−1/2} + (3/2)x^{−2/3} + (5/4)x^{−4/5}，r₂(x) = (4/3)x^{−3/4} + (6/5)x^{−5/6} + (10/9)x^{−9/10}。E₃ = O(x^{−1/2}(log x)^{−1})，远小于其他项。
5. **J_m 的界**（定理 7，p.7；§3）：指数型 J_m(x) ≤ A_m(x₀,σ₀)(log x)^B exp(−C√((m+1) log x)) 与对数型 J_m(x) ≤ δ̃_{m,ℓ}(x₀)/(log x)^ℓ（x₀ ≥ e^{20}），用 Kadiri–Lumley–Ng [17] 的显式零密度估计与 FKS [12] 的分区域技巧。
6. **|θ(x) − x|/(x log x)** 用定理 1 的最好界；最后由引理 18、17（关于 g_{a,b,c}(x) = x^{−a}(log x)^b exp(c√log x) 的单调性）化成 (log x)^ℓ 分之常数的形状。
7. **小范围的数值**（§6，p.35–36；引理 33）：表 13–18 通过对每个素数逐个累加算到 e^{30}。引理 33：p_n > exp(√ℓ)，x ∈ [p_n, p_{n+1}) 时 |λ(x) − log log x − M| ≤ α_n/(log x)^ℓ，α_n = (log p_n)^ℓ·max(|Σ_{p≤p_n} 1/p − log log p_n − M|, |Σ_{p≤p_n} 1/p − log log p_{n+1} − M|)。证明用到 RS 的 Σ_{p≤x} 1/p − log log x − M < 1/log²x（x > 1）来说明 f(x) = (log x)^ℓ(Σ_{p≤x} 1/p − M − log log x) 在 [p_n, p_{n+1}) 上递减（x ≥ 10）。

## 3. 对我们的含义

- 【原文】这是目前对 λ(x) 最系统的显式界（指数型与对数型，x₀ ≥ 2 全覆盖），并修正了 Dusart 2016 中无效的 Mertens 推论。
- 【推断，数字已用脚本核算】但对研究台的「中段」命题（e¹⁰ < x ≤ 10¹²，上界 2/(√x log x)、下界误差 2.964·10⁻⁶/log x）它**不够用**：
  - 上界一侧只差约 2 倍：对数型界在 x 处的值与 BJV 引理 16 的 2/(√x log x) 相比——x = e¹⁰：本文 x₀ = 1000 行 2.25·10⁻³（x₀ = 2 行 3.69·10⁻³）对 1.35·10⁻³；x = e²⁰：表 4 的 9.46·10⁻⁶ 对 4.54·10⁻⁶；x = e²⁵：6.1·10⁻⁷ 对 3.0·10⁻⁷。即解析方法能拿到约 2 倍于计算结果的常数，拿不到「2」本身。
  - 下界一侧差 4 个数量级：目标误差 2.964·10⁻⁶/log x 在 x = e¹⁰ 处是 1.3·10⁻⁷，在 x = 10¹² 处是 1.07·10⁻⁷；而任何只用到 |θ(t) − t| ≤ c√t 的估计都只能给出 O(c/(√x log x)) ≈ 1.3·10⁻³·c 的误差。
  - 指数型 (23) 在 log x = 20、28 处分别约 0.83、0.48（按 0.8746 计；按 C = 0.8477 为 0.93、0.55），对这些 x 没有用处。
- 【推断】它给出了「解析推导能走多远」的清楚答案：由 (34)/(54)，误差的主项是 (θ(x) − x)/(x log x) 加一个零点和的尾积分。只用 |θ(t) − t| ≤ c√t 时，尾积分 ≤ c·∫_x^∞ (1+log t)/(t^{3/2} log²t) dt，数值上这个积分 ≈ 1.86/(√x log x)（x = e¹⁰ 处），所以总误差 ≈ 2.86c/(√x log x)；要突破必须利用零和的振荡，即本文的 J_m 估计，而那只在很大的 x 处才有优势。
- 【推断】(39) 是 RH 下的界 (3 log x + 4)/(8π√x)：x = e¹⁰ 处为 9.1·10⁻³，是 2/(√x log x) 的 6.8 倍、下界常数 2.964·10⁻⁶/log x 的 7·10⁴ 倍。即便假设 RH 也推不出中段命题；中段命题本质上是一个关于实际零点相位的数值事实（参见 Büthe, arXiv:1503.01277：Δ_M(x) 在 1 ≤ x ≤ 10⁸ 全为正，首次变号在 e^{495.7} 之前）。
- 【原文】p.2 提到：自 2026 年初起，Tao 主持的 Integrated Explicit Analytic Number Theory Network（IPAM）开始用 Lean 形式化这些论文（包括 [4] BKLNW、[12] FKS、[13] FKS-PNT、[6] Chirre–Helfgott）。若研究台要做同类形式化，这是最相关的既有项目。

## 4. 备注

- 预印本 v1，致谢里写明「The authors used ChatGptPlus in the formatting of the tables in the appendix」；表 13–18 因断电而截断在 e^{30}（p.35）。引用具体数值前建议独立核算。

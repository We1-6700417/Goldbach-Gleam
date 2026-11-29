# 从三个显式界推出倒对数误差预算

开放任务 `L-goldbach-cut-847f14d53a396a2f89b41671` 希望对每个整数 $n\ge10^{12}$ 证明

$$
\left|\sum_{k\le n}\Lambda(k)-n\right|\le \frac{n}{10080\log n}.
$$

由 `Chebyshev.psi_eq_sum_Icc` 及整数下取整等式，可把有限和识别为 $\psi(n)$。研究台已有一套拆题，渐近子题已通过核验，另一条子题仍要求给所有有限截点作统一证明。下面的路线用三个出版界给出精确的比较常数。 [研究台任务](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-847f14d53a396a2f89b41671)

| 范围 | 用到的界 | 比较方法 |
| --- | --- | --- |
| $10^{12}\le x\le10^{19}$ | Büthe 定理 2 的 $0.94\sqrt{x}$ | $\log x\le76$ 且 $\sqrt{x}\ge10^6$，故 $10080\cdot76\cdot0.94 < \sqrt{x}$。 |
| $x>10^{19}$，$\log x\le71$ | Chirre–Helfgott 推论 1.3 的 $\pi x/(3\cdot10^{12})+113.67\sqrt{x}$ | $\sqrt{x}\ge10^9$，由此右侧至多 $x/10^6$，再用 $10080\cdot71<10^6$。 |
| $\log x>71$ | Chirre–Helfgott 公式 (10.3) 的 $34.409x/(\log x)^4$ | $34.409\cdot10080<71^3$。 |

第一段用 $10\le2^4$ 和 $\log 2\le1$ 取便于核验的粗界 $\log x\le76$。第二段的线性项可用 $\pi<4$ 估计。第三段的出版结果从 $x\ge69991$ 起成立，已被任务下界覆盖。 [Büthe，定理 2](https://arxiv.org/pdf/1511.02032v2) · [Chirre–Helfgott，推论 1.3 与公式 (10.3)](https://arxiv.org/html/2512.15709v1)

附带的 Lean 定理核验了上表的纯比较步骤。要闭合研究台任务，仍需把三条数论界作为已核验的 Lean 定理接入，尤其是 Büthe 的有限零点证书和 Chirre–Helfgott 的显式估计。 [比较定理](../../lean/proofs/psi-inv-log-comparison/PsiInvLogComparison.lean) · [参考文献 BibTeX](../../papers/psi-large-bound-2026-11-29.bib)

2026-11-29 使用协作仓库固定的 Lean 4.36.0 和 Mathlib 运行 `lake env lean` 检查该文件，退出码为 0。

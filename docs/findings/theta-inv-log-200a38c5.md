# Chebyshev θ 在 x > exp(100) 的显式误差界

任务 `L-goldbach-cut-200a38c59daebc5a6b312766` 要求对每个实数 $x>e^{100}$ 证明 $|\theta(x)-x|\le 10^{-6}x/\log x$。已用 `We1-6700417` 领取证明任务。按完整任务编号检索官方 GitHub Discussions 得到零条结果。它是 Mertens 倒数素和尾界路线中的一条前提。 [研究台任务](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-200a38c59daebc5a6b312766)

## 由文献估计推出原命题

令 $y=\log x>100$。本地 Lean 证明给出 $0\le\psi(x)-\theta(x)\le 10^{-9}x/y$，并给出 $\sqrt{x}\,y\le 10^{-13}x$。由三角不等式，$|\psi(x)-x|y\le 999\cdot 10^{-9}x$ 即足以得到目标。 [Lean 证明](../../lean/proofs/theta-inv-log/ThetaFromPsiEstimates.lean)

- 若 $100<y\le326$，Chirre–Helfgott 推论 1.3 给出 $|\psi(x)-x|\le(\pi/(3\cdot10^{12}))x+113.67\sqrt{x}$。乘以 $y$ 后，右边至多 $[4\cdot326/(3\cdot10^{12})+113.67\cdot10^{-13}]x<999\cdot10^{-9}x$。 [推论 1.3](https://arxiv.org/html/2512.15709v1)
- 若 $y>326$，同文公式 (10.3) 给出 $|\psi(x)-x|\le34.409x/y^4$，适用范围 $x\ge69991$ 在本分支自动满足。因 $34.409<999\cdot10^{-9}\cdot326^3$，乘以 $y$ 后仍有 $|\psi(x)-x|y<999\cdot10^{-9}x$。 [第 10.1 节](https://arxiv.org/html/2512.15709v1#S10.SS1)

这给出依引文可复核的全区间证明。两个出版估计在 Lean 文件中仍是显式前提。固定线性项给出的 $\psi$ 界只用于第一段，因为 $y$ 无上界。四次对数界若单独应用于起点 $y=100$，其误差预算为目标的 $34.409$ 倍。

## Schoenfeld 路线与研究台限制

已核验的社区模块 `Conjectures.Goldbach.RhSchoenfeldPsi` 从 RH 型无零半平面推出 $|\psi(x)-x|\le \sqrt{x}(\log x)^2/(8\pi)$。另一份本地 Lean 文件以 Mathlib 的素数幂界为基础，证明 $\sqrt{x}(\log x)^3\le10^{-9}x$，并把上述 $\psi$ 界推出完整的目标结论。该路线覆盖所有 $x>e^{100}$。 [Lean 证明](../../lean/proofs/theta-inv-log/ThetaFromSchoenfeld.lean) · [Schoenfeld 原文](https://doi.org/10.1090/S0025-5718-1976-0457374-X)

Goldbach 上游仓库内置 Alpöge 的 RH 证明紧凑版。它可以在本地作为无零结论的来源。当前的任务回执没有列出 `ResearchSupport.GRH`，官方客户端及权威核验流程也暂时拒绝该模块和 `ResearchSupport.GRHSource.*`。截至本次核对，研究台尚缺一条可用的无条件显式 $\psi$ 界。 [上游证明](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) · [独立核验日志](https://math.mit.edu/~drew/shortgrh/) · [官方参与指南](https://www.movan.tech/goldbach/join.txt)

参考文献见 [专题 BibTeX](../../papers/theta-inv-log-200a38c5.bib)。

# 低区间 $10^{12}<x\le10^{13}$ 的剩余路线评估

## 任务的真实结构

原题 `L-goldbach-cut-7e2611df8d15610ba31960b9` 的陈述是 $\sum_{p<x}1/p\le\log\log x+M+6836\times10^{-9}/\log x$，$x>10^{12}$。证明文件已经导入两个社区模块：`Conjectures.Cuts.Task7beeddf299b6c1a134d9ee3f` 覆盖 $10^{13}<x\le10^{15}$，`Task0bd618e7ccb28ef21fdf6501` 覆盖 $x>10^{15}$。剩余的 `sorry` 只是 $10^{12}<x\le10^{13}$。本地已核验的 RH 转移定理把这一段化成 $\psi(n)-n\le6.836\times10^{-6}n-1.12\sqrt n$，$10^{12}\le n\le10^{13}$。

`Task7beeddf` 是一个**依赖 RH** 的证明，它带有 5,071 对 Riemann–Siegel 核验过的零点包围区间、三角函数表，以及带相位的显式公式机器。它的解析引理的参数范围从 $x=10^{12}$ 起，但网格区间写死在 $\log x\in[29.9336,30.8756]$，共 5,143 行。平台已接受这个证明，说明 RH 可用，而且这种规模的内核计算能过 20 分钟的复核时限。生成这些数据的脚本不在仓库里。

## 数值前提

用公开文件里的 10,142 个零点中心值做浮点估计（`scripts/compute/probe_phased_main_term.py`，不做定向舍入）。记 $x=e^L$，主项按 $\psi(x)-x\approx-2\sum_{\gamma>0}\Re(x^{i\gamma}/\rho)$ 计算，以 $\sqrt x$ 为单位。

| 量 | 范围 |
| --- | ---: |
| 主项，$L\in[\log10^{12},\log10^{13}]$，步长 $10^{-4}$ | $[-0.672,\ 0.651]$ |
| 允许误差 $6.836\times10^{-6}\sqrt x-1.12$ | $[5.716,\ 20.497]$ |
| 最小余量 | $5.611$，在 $L=27.6328$ |
| 相邻格点主项最大变化，步长 $10^{-4}$ | $0.052$ |
| 相邻行主项最大变化，行宽 $2\times10^{-3}$ | $0.355$，全区间 1,151 行 |

所以在 RH 下只要有一个尾项足够小的显式公式，整个区间只需要一两千行网格，每行一万项，内核时间在分钟量级。计算侧不是瓶颈。

## 为什么现有机器到不了 $10^{12}$

`Task7beeddf` 和 `RhSchoenfeldPsi` 用的是 Riesz 加权公式 $\sum_{n\le x}\Lambda(n)(1-(n/x)^\mu)$。对上界取 $\mu<-1$，推论是 $\psi(x)-x\le x/(\lambda-1)+\sqrt x\,\lambda\,\mathrm{zeroSumW}(\lambda-\tfrac12)+3$。它有两项无法同时压小的代价：

- 溢出项 $x/(\lambda-1)$ 要低于 $\sqrt x$，就要 $\lambda\ge10^6$。
- 零点尾部 $(10^4,\lambda]$ 的绝对值和约为 $14\sqrt x$，远超 $5.716$。把它变成带相位的头部需要约 $1.4\times10^6$ 个已核验零点。

一般的平滑公式都有这个两难：溢出项不超过 $\varepsilon\sqrt x$ 要求平滑尺度不低于 $\sqrt x/\varepsilon$，而核的衰变又要求零点核验到同样的高度。在 $10^{12}$ 处 $\varepsilon\approx5$，即需要约 $2\times10^5$ 高度、$5\times10^5$ 个零点。公开框架在 $x\approx10^{13}$ 能用，是因为那里的允许误差有 $20.5\sqrt x$。它最多向下延伸到约 $6\times10^{12}$，再往下不行。

## 候选路线

**R1，RH 加截断显式公式加现有零点。** 用不带平滑的截断公式 $\psi(x)=x-\sum_{|\gamma|\le T}x^\rho/\rho-\log2\pi-\tfrac12\log(1-x^{-2})+R(x,T)$。在 RH 下 $|R(x,T)|\ll\sqrt x\log^2(xT)/T$，没有溢出项；取 $T=10^4$ 时尾项约 $0.02\sqrt x$。头部用公开的 10,142 个零点带相位计算，网格一两千行，再接本地已核验的转移定理。计算侧便宜且数值上已验证。**缺的是解析定理本身：受信索引里没有任何模块给出带显式常数的 RH 截断显式公式。** 公开文件有矩形 Cauchy 积分和 Perron 核的脚手架可以复用，但水平线上的 $\zeta'/\zeta$ 估计、$T$ 避开零点的条件和余项的显式界都要新写。估计数千行 Lean，数周工作，是唯一能完整做出命题的路线。

**R2，在现有平滑框架里补零点。** 需要 RH 核验到高度 $3\times10^5$，约 $5\times10^5$ 个零点。每个零点的数据约 50 字节，总量 25 MB，超过单文件 2 MiB 上限；内核重放两亿多项，超过 20 分钟。不可行。

**R3，无条件路线。** 未核验的零点可能偏离临界线，$x^{\beta}$ 比 $\sqrt x$ 大得多，要把误差压到 $10^7$ 需要约 $10^{10}$ 个零点。不可行。

**R4，内核重放 Mertens 表或逐块筛证书。** 已分别由内核吞吐基准和证书体积排除。

## 结论

没有便宜的完整路线。最便宜的是 R1，代价集中在一个尚不存在的形式化定理上。进入之前建议先用一到两天确认文献里最合适的显式陈述，并盘点可复用的公开引理，再决定是否投入。
## 文献核实后的修正

上一节的 R1 假设截断显式公式在 RH 下的余项是 $\sqrt x\log^2(xT)/T$，这个假设是错的。文献里的精确陈述是：

- Cully-Hugill 与 Johnston 给出无条件、带显式常数的截断公式：$\psi(x)=x-\sum_{|\gamma|\le T}x^\rho/\rho+E(x,T)$，$|E(x,T)|\le M x\log x/T$，例如 $x\ge40$、$T<(x^{1/2}-2)/2$ 时 $M=5.03$。[IJNT 2023](https://arxiv.org/abs/2111.10001) · [arXiv 2402.04272](https://arxiv.org/abs/2402.04272)
- Goldston 在 RH 下证明 $f(x,T)=|\psi(x)-x+\sum_{|\gamma|\le T}x^\rho/\rho|\ll x/T+\sqrt x\log T$，$T=O(\sqrt x)$。Littlewood 的古典结果要求 $T\ge x^{1/2}$。[Goldston 1982](https://matwbn.icm.edu.pl/ksiazki/aa/aa40/aa4034.pdf) · [MathOverflow 综述](https://mathoverflow.net/questions/451823/on-the-error-term-of-the-riemann-explicit-formula)
- Schoenfeld 定理 10 和 2026 年的显式版本用的都是全部零点，$|\psi(x)-x|\le\sqrt x\log x(\log x-\log\log x)/(8\pi)$。[Schoenfeld 1976](https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1976_v030_n134/2005976.pdf) · [Sharper bounds assuming RH](https://www.sciencedirect.com/science/article/abs/pii/S0022314X26000090)

两个版本都有 $x/T$ 项。在 $x=10^{12}$、$T=10^4$ 时这一项就是 $100\sqrt x$。即使把 $T$ 取到 $\sqrt x=10^6$，Goldston 的界给出约 $14.8\sqrt x$，仍超过 $5.716$。所以不带平滑的截断公式在 $10^{12}$ 处用任何数量的已核验零点都达不到目标，R1 不成立。

平滑框架的结论不变：需要相位头部延伸到约 $7\times10^4$ 高度，即约九万个零点。公开模块的文件已有 2,052,430 字节，占 2 MiB 上限的 98%，装不下更多零点数据；直接和间接导入合计最多 16 个模块，也拆不开。Mathlib 只有 Hardy $Z$ 函数和零点枚举等基础结果，没有 Perron 公式或截断显式公式。受信索引里唯一相关的是协作仓库自己的 Riesz 平滑版本。

Büthe、Platt 与 Trudgian 等人的强界都依赖大规模计算出的零点（高度到 $10^{11}$ 或 RH 验证到 $3\times10^{12}$），不是可形式化的短证明。[Büthe 2016](https://arxiv.org/abs/1511.02032) · [Platt–Trudgian 2021](https://arxiv.org/abs/2004.09765) · [Broadbent 等 2021](https://link.springer.com/article/10.1007/s11139-022-00616-x)

结论修正为：在平台给定的文件上限和复核时限下，没有任何已知路线能完成 $10^{12}<x\le10^{13}$ 这一段。
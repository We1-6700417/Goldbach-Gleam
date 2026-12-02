# Mertens 尾项上界在 $10^{12}$ 附近的常数缺口

研究台题目 `L-goldbach-cut-7e2611df8d15610ba31960b9` 比较 $\sum_{p<x}1/p$ 与 $\log\log x+M_0$，要求在 $10^{12}<x\le e^{100}$ 上将单侧误差控制在 $6.836\times10^{-6}/\log x$ 以内。上游快照 `e55f64b25c0c67ffaa128397db985d1e37bb21a8` 已有两条适用的公开证明，分别覆盖 $10^{13}<x\le10^{15}$ 和 $x>10^{15}$。待形式化的区间为 $10^{12}<x\le10^{13}$。 [题目](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-7e2611df8d15610ba31960b9) · [第一段](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean#L16026) · [第二段](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task0bd618e7ccb28ef21fdf6501.lean#L339)

## RH 估计的常数比较

公开证明 `Task0bd618e…` 从 GRH 和分部求和得到 $(3\log x+6)/(8\pi\sqrt{x})$ 的误差界。在 $x\downarrow 10^{12}$ 时，这个界约为 $3.537\times10^{-6}$，允许的误差约为 $2.474\times10^{-7}$。Lee–Nosal 的 $3\log x/(8\pi\sqrt{x})$ 也超过同一端点附近的目标。用 Lean 4.36.0 在题目范围内的 $x=2.25\times10^{12}$ 验证了第一个界严格大于目标误差。 [公开 Lean 估计](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task0bd618e7ccb28ef21fdf6501.lean#L117) · [Lee–Nosal](https://doi.org/10.1016/j.jnt.2025.12.003) · [Lean 常数比较](../../lean/scratch/mertens-upper/CheckSchoenfeldAllowance.lean)

## 相邻区间的零点证书

`Task7beeddf…` 用 10,142 个已认证的零点包围区间估计带相位的零点和，正式覆盖的对数区间从 29.9336 起。[浮点探针](../../scripts/compute/mertens_zero_gain_probe.py) 从公开文件读取同一批零点中心，在更靠左的样本点试算九个平滑参数。计算省略零点包围误差，所以结果是偏宽松的数值诊断。

| 样本 $x$ | 九个参数中的最佳增益 | 所需增益 |
| ---: | ---: | ---: |
| $10^{12}$ | 8.6032 | 18.8384 |
| $2\times10^{12}$ | 8.4862 | 17.2722 |
| $6\times10^{12}$ | 8.7416 | 12.3025 |
| $8\times10^{12}$ | 8.3645 | 10.2534 |
| $10^{13}$ | 8.5568 | 8.4097 |

这个试算支持继续寻找更强的有限区间估计，或者显著减少零点和的剩余误差。表中的比较只对测试过的参数和证书成立。

## 文献路线

Johnston–Starichkova 的引理 3.2 已经证明了题目所需的数学不等式。其有限区间论证在分部求和中使用了 Büthe 的 $t-\theta(t)\le1.95\sqrt t$，并对端点项另作估计。在此次检查的研究台源码里，覆盖所需区间的 Büthe 界仍然出现在拆题证明的假设中。Broadbent 等人的显式公式可以改善积分中的零点估计，但公式中依然有端点项 $(\theta(x)-x)/(x\log x)$。[Johnston–Starichkova](https://arxiv.org/html/2208.01229v3#S3) · [Büthe](https://arxiv.org/abs/1511.02032) · [Broadbent 等](https://arxiv.org/html/2608.01498v1) · [参考文献](../../papers/mertens-upper-2026-12-02.bib)

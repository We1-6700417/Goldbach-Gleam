# Mertens 上界的零点证书规模

在任务 `L-goldbach-cut-7e2611df8d15610ba31960b9` 剩余的 $10^{12}<x\le10^{13}$ 内，检查了已公开的相邻区间证明是否能复用同一批零点。该证明把低零点的带相位贡献单独计算，并对其余零点用统一的绝对值上界。[研究台任务](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-7e2611df8d15610ba31960b9) · [公开证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean)

## 同一批零点无法覆盖左端

公开证书的 10,142 个区间各保证存在一对共轭零点。即使对每对零点都取相位贡献的上界，这批区间的贡献也小于 $17.233$。另一方面，在 $10^{12}\le x\le1.01\times10^{12}$，公开方法对任意 $\lambda\ge250000$ 的贡献要求都大于 $17.31$，这里已经省去了素数幂和尾积分的误差开销。该比较用 Lean 4.36.0 核验。它针对这批区间能保证的贡献，不限制其他零点、重复度或其他解析方法能给出的改进。[Lean 常数比较](../../lean/scratch/mertens-upper/CheckOldBoxMass.lean)

Lean 中的质量上界来自公开证书中的整数表。记零点中心为 $q/10^9$，包围半径为 $(r+1)/10^9$。逐项向上取整计算 $4\times10^{21}/(q-r-1)$，得到整数和 `17232147611669`。除以 $10^{12}$ 后，再乘平滑参数的系数 $\lambda/(\lambda-1/2)$，即为证明中的上界。这个整数和可用原有脚本复现。[整数复算脚本](../../scripts/compute/mertens_zero_gain_probe.py)

## 扩展零点表后的数值试验

用 Odlyzko 的前 2,001,052 个零点表，对每个样本试五个平滑参数。扫描首批有序零点时，在 $x=10^{12}$、$\lambda=360001$ 的样本中，达到所需贡献的前缀有 745,581 个零点，高度约 459,295。允许从全表选择贡献最大的项后，同一个点、同一个参数仍用了 570,002 个零点。试验采用候选转移常数 $1.12$，并扣除了表列包围半径对应的相位修正。表中是浮点结果，结论限于采样点和试过的参数。[Odlyzko 零点表](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/) · [估算脚本](../../scripts/compute/mertens_required_zero_height.py)

| 样本 $x$ | 达到贡献要求的前缀长度 | 最高零点高度 |
| ---: | ---: | ---: |
| $1.00000\times10^{12}$ | 745,581 | 459,295.20 |
| $1.58489\times10^{12}$ | 460,175 | 296,215.98 |
| $2.51189\times10^{12}$ | 262,858 | 178,466.67 |
| $3.98107\times10^{12}$ | 131,252 | 95,562.94 |
| $6.30957\times10^{12}$ | 46,170 | 37,678.63 |
| $1.00000\times10^{13}$ | 9,601 | 9,536.21 |

数据使用 SageMath 的 `database_odlyzko_zeta-20061209.tar.bz2` 镜像，校验发布方的 SHA-256 后从中提取 `zeros6`。脚本也接受作者发布的纯文本或 gzip 版本。按旧证书每个中心 44 位的十六进制编码，仅左端稀疏样本的中心就需要约 6.27 MB 文本，还要另行核验零点和连续区间覆盖。继续用同一编码直接扩大零点表会超过研究台的单文件上限。[SageMath 版本与来源](https://doc.sagemath.org/html/en/reference/spkg/database_odlyzko_zeta.html) · [SageMath 校验文件](https://github.com/sagemath/sage/blob/develop/build/pkgs/database_odlyzko_zeta/checksums.ini) · [研究台参与指南](https://www.movan.tech/goldbach/join-zh.txt) · [参考文献](../../papers/mertens-zero-certificate-2026-12-03.bib)

## 足以闭合证明的单侧端点界

把相邻题使用的素数幂比较降到 $x\ge10^{12}$。Schoenfeld 估计控制平方根处的 $\psi$，再分别估计立方和更高奇次幂，得到 $0.992\sqrt{x}\le\psi(x)-\theta(x)\le1.03\sqrt{x}$。分部求和中，素数幂积分贡献至多 $2.06/(\sqrt{x}\log x)$，端点的素数幂贡献至少抵扣 $0.992/(\sqrt{x}\log x)$。已公开的平滑积分界再给出 $0.048/(\sqrt{x}\log x)$。因此用 $1.12/(\sqrt{x}\log x)$ 可以覆盖总修正。Lean 4.36.0 已核验这条转移界。[Schoenfeld 估计的 Lean 证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean#L14969) · [平滑积分界的 Lean 证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Taskde67ca17a3701bf360224c4c.lean#L398)

剩下的点值估计是 $(\psi(x)-x)/\sqrt{x}\le6.836\times10^{-6}\sqrt{x}-1.12$。在左端 $x=10^{12}$ 时，右侧为 $5.716$。因此，一个足以覆盖整段的统一估计是 $\psi(x)-x\le5.716\sqrt{x}$，也可以直接证明随 $x$ 放宽的点值界。

已在 Lean 4.36.0 中接通公开的 Schoenfeld 估计、平滑积分界和这条转移界，并核验了从含端点的和到题目严格端点 $\sum_{p<x}1/p$ 的比较。所得定理明确以 RH 和上述点值界为假设，公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。点值界仍待证明。

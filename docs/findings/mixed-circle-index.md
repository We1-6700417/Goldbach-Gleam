# 有限圆法混合素数符号补偿项研究索引

[研究台原题](https://www.goldbach.tech/?lemma=L-goldbach-finite-circle-mixed-prime-signed-complement) 要求题面范围内的**每一个偶数**都满足严格下界。官方题目尚未证明。以下文件均为研究资产。冻结命题没有附加假设，尤其没有完整 GRH 假设。

令 \(R(n)\) 为精确窗口中两边都是真素数的对数配对质量，\(M(n)\) 为 105 阶真实主弧系数。核心目标为
\[
 D(n)=\frac{R(n)-M(n)}{H}+\frac14>0.
\]
原题中出现的 1050 已由积分可加性精确消去。

## 最接近原题的三项结果

| 方向 | 已经得到 | 仍缺少 |
|---|---|---|
| [主弧逐点估计](major105.md) | 真实主弧与连续双窗模型的差小于 \(0.003H\)。所有 \(n\) 均有 \(0.650764H<M(n)<2.956791H\) | 解析估计完全形式化。即便采用此上界，仍需同一 \(n\) 的真配对质量 |
| [原不等式的局部密度](signed-density.md) | 全部目标中超过 2% 达标，任意 \(10^{10}\) 个连续目标中超过四千万个达标。[改进的短区间估计](short-frame.md)给出每 1 630 001 个连续目标至少 312 个达标，每 1 980 001 个至少 7 609 个达标 | 排除每一个例外 |
| [逐点素数加三因子](three-factor-margin.md) | 第二项放宽至无平方因子且至多三个素因子，质量 \(R_3(n)\) 对每点有 \((R_3(n)-M(n))/H+1/4>0.10695\) | 分离第二项为合数时的贡献 |

表内三项都是纸面推导和有理数证书，部分步骤有 Lean 引理。尚无原题的官方核验结果。主弧估计已经排除了旧的 \(0.73H\) 统一预算，例如 \(M(L+2)>1.58H\)。[计数桥接](pointwise-bridge-2026-12-18.md) 中的固定数字带有主弧前提。它不能用作所有目标的充分门槛。

## 独立的 Lean 核验证书

| 主题 | 已通过内核的范围 |
|---|---|
| [Fourier 正交性](../../lean/scratch/mixed-circle/MixedOrthogonality.lean) | 原式与 \(D(n)>0\) 等价，窗内对数权重在 \((1737.08,1763.35)\) 内 |
| [第一窗及反射窗](chebyshev-reflected-prime-floor-2026-12-19.md) | 第一窗至少 \(9.237\cdot10^{15}\) 个素数，每个 \(n\) 对应的反射窗至少 \(2\cdot10^{14}\) 个素数 |
| [双素数总量](window-pair-aggregate-2026-12-19.md) | 窗内真配对总数至少 \(7.2468\cdot10^{28}\)，至少 \(2.2\cdot10^{12}\) 个目标各有 \(10^{11}\) 对 |
| [短区间取样](sample-sieve.md) | 每 30 030 个大于 103 的连续整数中，素数至多 4 315 个 |
| [五因子计数](five-factors-lean.md) | 每个目标至少 \(1.116\cdot10^{15}\) 对，两数各至多五个素因子，质量超过 \(1.938H\) |
| [四因子筛](four-window.md) | Lean 核验每个目标至少 \(1.221\cdot10^{15}\) 个位置两边各至多四个素因子 |
| [五点证书](window-pair-route-2026-12-19.md) | \(L,L+2,(L+C)/2,C-2,C\) 各有四对真素数，Lucas 证书由内核验证。抽样仅用于探测量级 |

## 其他筛法结果与限制

* [短区间联合估计](short-frame.md)改进了[初步的短区间结果](short-signed.md)。每 2 920 001 个连续目标中，至少 793 个同时有 340 600 000 000 001 对或更多窗内真素数，且补弧和大于 \(-0.222H\)。其中从矩前提到个数的推理已通过 Lean，解析输入仍依赖纸面证明。
* [两边合计四个因子](four-factors.md) 和 [第一项为素数、第二项四个因子](prime-plus-four.md) 使用不同的放宽集合。仅靠两项下界不能推出交集的下界。
* [对数坐标平滑](prime-plus-three.md) 及 [大模数改进](prime-sieve-limits.md) 中的第二份文档排除了固定网格估计下只调整初筛深度和截断点就能得到两因子下界的方案。
* [改进后的三因子结果第 5 节](three-factor-margin.md) 证明其合数有符号贡献的全体平均超过 \(1.4148H\)。所以用 \(0.10695H\) 的最小余量去统一支付合数贡献不可行。
* [最小分拆](minimal-api-window-obstruction-2026-12-19.md) 不能直接提供本题窗口中所需的表示数。

## 复算与核验边界

在仓库根目录用指定环境复算所有主表。运行时间主要用于生成最多到 \(2^{24}\) 的小素数表。

```powershell
$python = 'C:\Users\w1857\miniconda3\envs\goldbach\python.exe'
foreach ($script in 'mixed_model','major105','four_factors','prime_plus_four','signed_density','prime_plus_three','prime_sieve_limits','three_factor_margin','short_signed','short_frame') {
    & $python "scripts/compute/$script.py"
    if ($LASTEXITCODE -ne 0) { throw "$script returned $LASTEXITCODE" }
}
```

这些程序没有逐一枚举 \(10^{18}\) 规模的素数，依赖的解析引理见各文档和 [papers](../../papers) 中的 BibTeX。Lean 部分位于 [lean/scratch/mixed-circle](../../lean/scratch/mixed-circle)，使用 4.36.0 与相应 Mathlib。各证明依赖顺序见分项文档。官方文件和官方提交需由研究台 CLI 独立处理。

## 2026-12-19 的新增逐点资产

补弧方向的最新证书见
[energy-window-tight-2026-12-19.md](energy-window-tight-2026-12-19.md) 和
[minor-phase-tight-energy-2026-12-19.md](minor-phase-tight-energy-2026-12-19.md)。
它们把全局绝对值界降到 `40H`，把统一平移预算降到 `80H`，仍不足以达到
题目的 `H/4` 余量。主弧预算的逐类接口见
[major105-residue-bridge-2026-12-19.md](major105-residue-bridge-2026-12-19.md)。





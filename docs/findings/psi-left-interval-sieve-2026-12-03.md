# Chebyshev ψ 左端小段的整数筛计算

在 $[10^{12},1.01\times10^{12}]$ 上取 $4{,}000{,}000$ 的整数步长。离线程序用整数筛和有向定点运算给出每个网格端点的 $\psi(b)-b$ 上界。2,500 个筛块共计 361,840,208 个素数和 370 个指数至少为 2 的素数幂。最大的端点上界小于 $152{,}500$，出现在 $b=1{,}001{,}880{,}000{,}000$。起点的计算区间是 $[22{,}282.9761,52{,}948.3237]$，此处显示的两个端点向外取整。[复算程序](../../scripts/compute/psi_left_interval_probe.cpp)

设 $A=10^{12}$。利用 $\log(N!)=\sum_{j\le N}\psi(\lfloor N/j\rfloor)$，由 Möbius 反演得到

$$
\psi(A)=\sum_{j\le A}\mu(j)\log(\lfloor A/j\rfloor!).
$$

程序按 $\lfloor A/j\rfloor$ 分组。用线性筛求 $5\times10^7$ 以下的 Möbius 前缀和，再用 $M(q)=1-\sum_{j=2}^{q}M(\lfloor q/j\rfloor)$ 递归计算较大参数。绝对分母固定为 $D=2^{50}$。将对数参数按 2 的整数幂约到 $[1,2]$，再取 $y=(z-1)/(z+1)\le 1/3$。对 $\log z=2\sum_{k\ge0}y^{2k+1}/(2k+1)$ 保留 20 项，余项小于 $3^{-41}<1/D$。每次整数除法分别向下和向上取整。阶乘使用 Robbins 余项 $0<r_n<1/(12n)$，圆周率使用 $3.1415926<\pi<3.1415927$。[Robbins 原文](https://doi.org/10.2307/2308012) · [固定版 Mathlib 圆周率界](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Pi/Bounds.lean)

对每个筛块 $(a,b]$，按不超过 $\sqrt b$ 的素数筛去合数。每个素数的权重统一向上放宽至 $\log b$，其余素数幂各记入底数的对数。所得最大上界为 $171698909265690474442/D$，低于可用的端点预算 $1{,}716{,}000$。这个预算来自目标右侧在全段的最小值 $5{,}716{,}000$ 与最大网格步长 $4{,}000{,}000$ 的差。由 $\psi$ 的单调性，块中任意整数 $n$ 满足 $\psi(n)-n\le\psi(b)-b+(b-n)$。

## 复算

从仓库根目录运行。编译器需要支持 128 位整数。程序读取命令行参数并输出网格数据，复算无需下载数据。

```powershell
g++ -std=c++17 -O3 -Wall -Wextra -static scripts/compute/psi_left_interval_probe.cpp -o psi_left_interval_probe.exe
.\psi_left_interval_probe.exe --self-test
.\psi_left_interval_probe.exe --check-left > psi_left_interval_probe.csv
```

网格输出的三列依次是右端点、块内素数个数、$D$ 倍端点误差上界。自测用试除独立重算小素数表、六个小规模直接 $\psi$ 和三个长度为 20,000 的高位筛块。一次本机运行的起点计算约 12 秒，分段筛约 32 秒。

## Lean 核验

Lean 4.36.0 核验了 Möbius 商分组、Mertens 函数递推、Stirling 有效上界、实数网格覆盖，以及素数计数表的全部累积权重不等式。计数表中的 2,500 个值来自上面的分段筛。完整的 Lean 数值重放仍需核验每块的实际素数计数，并在 Lean 中得到 $\psi(10^{12})-10^{12}\le53{,}000$。[Möbius 恒等式](../../lean/proofs/mertens-upper/PsiFactorialIdentity.lean) · [Stirling 上界](../../lean/proofs/mertens-upper/PsiFactorialBounds.lean) · [网格算术](../../lean/proofs/mertens-upper/PsiLeftGridData.lean)

本地 Lean 已核验奇数筛与区间素数个数的对应关系，并用内核计算复核了 $(10^6,10^6+4{,}000]$ 恰有 305 个素数。首个高位块的筛基可压成 62,500 字节的位集，Lean 已复核该位集包含截至 1,000,001 的奇素数。用逐因子大位集重放首个完整高位网格块 $(10^{12},10^{12}+4{,}000{,}000]$ 时，Lean 进程因 GNU MP 无法继续分配 256,784 字节而退出。独立的 C++ 与 Python 筛均得到该块有 144,529 个素数。

将筛基位集改为分治解码后，Lean 内核约用 91 秒证明 $(10^{12},10^{12}+20{,}000]$ 恰有 724 个素数。该证明复用已由内核核验的公共筛基，包含截至 1,004,987 的奇素数，足以筛验整个左端区间。首个原始网格块的宽度为 $4{,}000{,}000$，完整网格计数仍待内核重放。[高位子块定理](../../lean/proofs/mertens-upper/prime-count/PackedSubblock.lean) · [筛算实现和授权](../../lean/proofs/mertens-upper/prime-count/README.md)

本地 Lean 还把网格证明接到了已有的 Schoenfeld 素数幂修正。接合定理仍以完整筛表和起点界为前提。

与 C++ 复算相同的 $2^{50}$ 定点对数算法已通过 Lean 核验。定理证明二进幂归约、20 项级数的有向舍入和一单位余项上界。Lean 内核计算的 $\log 2$、$\log(10^{12})$ 和 $2\pi$ 两个有理夹端的舍入结果，与独立整数程序一致。$D\log(10^{12})$ 的整数包围为 $[31109764100390175,31109764100391135]$。[定点对数证明](../../lean/proofs/mertens-upper/PsiFixedLog.lean)

Lean 已核验用这套运算和 Stirling 余项包围 $D\log(n!)$。在 $n=2,10^6,10^{12}$ 三处，Lean 内核给出的上下端点与独立整数程序逐项一致。起点的完整重放仍需校验 Mertens 递推的数值，并检查 Möbius 加权总和。[定点阶乘对数证明](../../lean/proofs/mertens-upper/PsiScaledFactorial.lean)

起点重放现在用两个长度不超过 $\sqrt N$ 的不交区间枚举不同的商，避免构造含 $N$ 项的集合。小值表用相邻前缀差核验，大值表用分组递推核验。随后按 Möbius 系数的正负选择阶乘对数的上下端点。Lean 内核在 $N=10^4$ 上实际核验了整个流程，得出 $\psi(10^4)-10^4\le15$。其中整数上界与独立 C++ 程序完全一致，本机复算约用 18 秒。目标起点 $10^{12}$ 的相同重放仍待完成。[商的枚举](../../lean/proofs/mertens-upper/PsiAnchorQuotients.lean) · [Mertens 表核验](../../lean/proofs/mertens-upper/PsiAnchorMertens.lean) · [完整内核实例](../../lean/proofs/mertens-upper/PsiAnchorReplayExample.lean)

当 $q=\lfloor N/d\rfloor>\lfloor\sqrt N\rfloor$ 时，该商只由一个除数下标 $d$ 产生，加权系数就是 $\mu(d)$。Lean 已核验这一替换，因此在 $N=10^{12}$ 处有 999,999 个大商项可以直接计算。起点的前 16,384 个除数下标已由 Lean 内核复算，$D$ 倍贡献的上界为 `1090819189513568684070325464`，约用 91 秒。C++ 的 `--large-block 1000000000000 0 16384` 给出相同整数。整个大商部分的全量核验见下文，余下的小商部分仍需内核核验。[目标起点的实测定理](../../lean/proofs/mertens-upper/PsiAnchorTrillionBlock.lean)

快版将 $[1,2)$ 分成 1,024 格，Lean 核验了全部格点对数包围，并证明格内余量的两项级数只需加一个定点单位。单独查表时，同一批 16,384 项约用 84 秒。再改用单次扫描有序素因子表的 Möbius 求值后，约用 56 秒。快版的加权上界为 `1090819189513582882434557740`，与独立 Python 复算逐位一致。对全体大商使用快版、保留原小商上界的整数试算给出总起点误差上界小于 $52{,}949$，低于 $53{,}000$ 的预算。大商部分现已全部由内核核验（见下文），小商部分在万亿点的数值仍待内核重放，因此这个总上界目前是外部整数计算。[查表及级数证明](../../lean/proofs/mertens-upper/PsiFixedLog.lean) · [内核实测](../../lean/proofs/mertens-upper/PsiAnchorTrillionBucketedBlock.lean) · [独立复算程序](../../scripts/compute/mertens_bucketed_large_probe.py)

尾块 $983{,}615<d\le999{,}999$ 已由 Lean 内核核验。利用已验证的素数位表，在分解过程中识别素数商并提前结束，耗时约从 226 秒降到 146 秒，$D$ 倍贡献的上界保持为 `899675647869713489901297`。分块合并已进行内核测试。全体 999,999 个大商项可用同一生成器产生 62 个分块及合并定理。[尾块核验](../../lean/proofs/mertens-upper/PsiAnchorTrillionFlaggedTail.lean) · [分块复算生成器](../../scripts/compute/generate_mertens_large_replay.py)

2026 年 12 月 4 日核验了小商的分部求和。令 $s=\lfloor\sqrt N\rfloor$、$M$ 为 Mertens 函数，小商贡献等于 $\sum_{q=2}^{s} M(\lfloor N/q\rfloor)\log q - M(\lfloor N/(s+1)\rfloor)\log(s!)$。因此只需计算普通对数和一个边界阶乘对数。Lean 已核验可分块相加的有向上界，并用同一 Mertens 表从头重放 $N=10^4$，将误差上界从 $15$ 收紧到 $14$。两个定理均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[分部求和和接合](../../lean/proofs/mertens-upper/PsiAnchorSmallParts.lean) · [完整内核实例](../../lean/proofs/mertens-upper/PsiAnchorReplayExample.lean)

用上面的 C++ 程序执行 `--small-parts 1000000000000 50000000`，得到小商贡献的 $2^{50}$ 倍上界 `-2878879858585000295142840`。叠加现有大商的独立整数上界 `1128778831894789770093344242`，得到起点误差上界小于 $40{,}140$。万亿点的两侧完整数值核验仍在进行。生成器的 `--output-dir` 可产生各自可编译的 Lean 模块。按序编译权重模块、批次模块和合并模块后可得到总上界，每个批次的 `.olean` 可单独保留。用 `--end 8 --block-size 2` 已在 Lean 验证这条合并流程。[独立整数程序](../../scripts/compute/psi_left_interval_probe.cpp) · [分块复算生成器](../../scripts/compute/generate_mertens_large_replay.py)

小商边界系数 $M(999{,}999)=212$ 已由 Lean 内核核验。商分组的双曲线递推先直接枚举小除数，再将另一侧改写为小下标的 Möbius 值。这次单核运行约 273 秒，检查了 8,192 个基表增量和 122 条递推。用 `python scripts/compute/PsiAnchorSmallTableGenerate.py` 可重生同一个 Lean 源文件。该递推直接扩展到万亿点的全体商仍有明显的成本瓶颈，取基表上限 $10^6$ 时约有 39.9 亿个候选项。分块编码的正负位图已通过 $n\le129$ 的实例跨页核验，每百万项约需 562,500 个十六进制字符。[递推及校验器](../../lean/proofs/mertens-upper/PsiAnchorSmallTable.lean) · [边界系数核验](../../lean/proofs/mertens-upper/PsiAnchorSmallTableEdge.lean) · [压缩编码](../../lean/proofs/mertens-upper/PsiAnchorSmallTablePacked.lean)

大商的另一种做法是在每块最小的商 $Q$ 处将 $\log(q!)$ 线性化。近似为 $\log(Q!)+(q-Q)\log Q$，余量在 $[0,(q-Q)^2/Q]$ 中，只需给正 Möbius 权重留出余量。Lean 核验了误差证明和真实尾部 480 项的定点上界。`python scripts/compute/mertens_moment_large_probe.py 1000000000000 0 999999 2048` 将近百万个阶乘对数减少到 15,909 个基点。与小商整数试算合并后，起点误差上界小于 $352{,}152$。全量合并值仍需在 Lean 核验。[近似误差定理](../../lean/proofs/mertens-upper/PsiAnchorLogMoment.lean) · [内核核验实例](../../lean/proofs/mertens-upper/PsiAnchorLogMomentExample.lean) · [整数复算](../../scripts/compute/mertens_moment_large_probe.py)

固定网格可以给起点留出更多误差。Lean 已按同一组 2,500 个整数数据重算全部权重，证明只需起点误差不超过 $1{,}500{,}000$。高次素数幂修正现在也有无条件的 Lean 证明，在整个左端小段上最多增加 $33{,}305$，低于网格证明使用的 $43{,}150$。平方项用素数筛证明可能的底数至多 368 个，三次方及以上用根的上界和 Mathlib 的 Chebyshev 界。整个左段目前只依赖起点上界和各块的真实素数计数上界。[素数幂修正](../../lean/proofs/mertens-upper/PsiLeftPrimePowers.lean) · [接合定理](../../lean/proofs/mertens-upper/PsiLeftGridData.lean)

完整首块 $(10^{12},10^{12}+4{,}000{,}000]$ 已有 Lean 证明，素数个数上界为 $144{,}529$。筛算只需证明每个划除项确实有一个真因子，因此允许生成器略过无效的划除步骤。把首块拆成 16 条宽 $250{,}000$ 的证书后，Lean 用约 62 秒通过，源文件约 545 kB。按首块尺寸逐块复制，2,500 块预计需要约 1.27 GiB 源码，超过协作仓库的 2 MiB 单文件上限。[首块证明及复算](../../lean/proofs/mertens-upper/prime-count/PsiLeftWitnessSieve.md) · [协作仓库参与指南](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/CONTRIBUTING.md)

将已核验的首块计数、素数幂修正和单调插值接合后，首个闭网格块 $[10^{12},10^{12}+4{,}000{,}000]$ 上的目标不等式只剩起点条件 $\psi(10^{12})-10^{12}\le1{,}500{,}000$。接合定理本身已通过 Lean 公理审计。[首闭块接合定理](../../lean/proofs/mertens-upper/PsiLeftCertifiedFirstCell.lean)

大商的线性化方案已经用 Lean 内核完整核验尾部 16,384 项，分 17 个基点，结果与 Python 有向整数计算逐位一致。将同样的分块比例应用到全大商部分，独立整数计算给出起点误差小于 $1{,}489{,}350$，在网格的新预算内。并发运行期间，这个尾块的单 Lean 线程重放用时约 276 秒。现有计算把 Möbius 权重用于三个分别求和的量，减少对数计算次数后尚未测到 Lean 的耗时改善。全量结果仍待 Lean 核验。[尾部线性化核验](../../lean/proofs/mertens-upper/PsiAnchorLogMomentTail.lean)

可以先执行 `python scripts/compute/generate_mertens_large_replay.py --output-dir lean/scratch/mertens-upper/large-replay` 生成逐项大商证书，再在配置好 `LEAN_PATH` 后执行 `scripts/compute/check_mertens_large_batches.ps1 -SourceDirectory lean/scratch/mertens-upper/large-replay`。脚本只在上一次 Lean 成功退出后保存正式 `.olean`，再次运行会跳过源文件与相应局部依赖均未变动的批次。若改了 `LEAN_PATH` 中的依赖，用 `-Rebuild` 重验。八项的生成、编译、断点续跑已复核。[续跑脚本](../../scripts/compute/check_mertens_large_batches.ps1)

截至 2026 年 12 月 4 日北京时间 11:13，62 个分块、共 31 个批次的逐项核验已全部完成，覆盖全体 999,999 个大商项。合并定理 `trillion_large_replay_bound` 证明

$$2^{50}\sum_{1\le d\le999{,}999}\mu(d)\log\bigl((10^{12}/d)!\bigr)\le\texttt{1128778831894789770093344242},$$

与独立整数复算逐位一致，`#print axioms` 只列出 `propext`、`Classical.choice` 和 `Quot.sound`。核验使用单线程，每批约 3.5 到 6 分钟，09:38 至 11:13 的续跑保留了此前已通过的 10 个批次，只重验了缺失的 21 个批次和合并模块。续跑脚本 `lean/scratch/mertens-upper/ResumeLargeReplay2.ps1` 由 `scripts/compute/check_mertens_large_batches.ps1` 的同一逻辑生成批次，并额外保留现有权重模块的编译产物，避免让已通过批次失效。起点现在只差小商部分的万亿点 Mertens 表重放及其与大商部分的接合。但内核吞吐基准表明这条路不可行：内核每秒只能做约 $10^5$ 个最简步骤，超过 $10^6$ 步后再慢一个数量级，而重放至少需要 $5\times10^8$ 项。详见[内核吞吐基准](./kernel-throughput-benchmark-2026-12-04.md)。

## 文献对全段的覆盖

Büthe 定理 2 给出 $|x-\psi(x)|\le0.94\sqrt{x}$，适用于 $11<x\le10^{19}$。在整个目标区间上，$6.836\times10^{-6}\sqrt n-1.12\ge5.716>0.94$。因此文献定理直接推出本题的全段 $\psi$ 估计，也覆盖左端小段。Lean 核验了这一推论，固定的上游快照仍缺覆盖 $10^{12}$ 的 Büthe 定理形式化证明。[Büthe 定理 2](https://arxiv.org/html/1511.02032v2#S1.Thmtheorem2) · [Lean 推论](../../lean/proofs/mertens-upper/PsiLeftGrid.lean) · [参考文献](../../papers/psi-left-interval-2026-12-03.bib)

## 旧零点数据在右端的复用试验

取平滑参数 $798001$，用公开的 10,142 个零点区间，在 $\log x$ 的 17 个网格点做有向整数运算。计入相位包围和网格间的曲率损失后，复算得到归一化增益下界 $8.458286789491$，高于候选右端区间 $9.998\times10^{12}\le x\le10^{13}$ 所需的 $8.427692301754$。Lean 已核验相位误差的估计和从统一增益界推出 $\psi$ 目标的代数步骤。有限网格的 Lean 重放以及与公开零点证书的接合仍待完成。[整数复算](../../scripts/compute/mertens_old_zero_box_tail.py) · [公开零点证书](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean)

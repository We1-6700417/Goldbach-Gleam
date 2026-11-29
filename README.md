# Goldbach-Gleam

这是参与 Goldbach 研究台的研究记录仓库。项目聚焦切比雪夫函数 $\theta$、$\psi$ 的显式误差界及其在 Mertens 和式中的应用，归档 Lean 证明、核验日志、数值实验和文献笔记。正式核验和发布由研究台及其协作仓库负责。 [Goldbach 研究台](https://www.goldbach.tech/) · [协作仓库](https://github.com/CGandGameEngineLearner/goldbach-proofs)

## 当前进展

截至 2026 年 11 月 29 日（北京时间），当前目标 `L-goldbach-cut-200a38c59daebc5a6b312766` 已认领，尚未提交，待核验数为 0。它要求证明

$$
x>e^{100}\quad\Longrightarrow\quad |\theta(x)-x|\le 10^{-6}\frac{x}{\log x}.
$$

- **RH 路线。** 从普通 RH 出发，经 Schoenfeld 的 $\psi$ 界和素数幂修正推出原命题。以 RH 为显式前提的推导已通过 Lean 4.36.0 核验，单文件提交稿已归档。接上上游 `ResearchSupport.GRH` 的端到端构建停在 `ValuationPair.lean:154` 的 `Subtype.ext` 类型错误。 [提交稿与构建说明](lean/proofs/theta-inv-log/submission/README.md)
- **文献路线。** Chirre–Helfgott 的两条 $\psi$ 估计在 $\log x=326$ 处分段，可推出整个区间的结论。Lean 已核验分段比较和素数幂误差预算，两条出版估计仍作为显式前提。 [推导与文献](docs/findings/theta-inv-log-200a38c5.md)
- **提交条件。** 官方指南仍显示生产核验停用 `ResearchSupport.GRH`，本题的 `gap.imports` 为 `[]`。待平台恢复 RH 核验且本题获准导入后，使用届时的上游版本重跑完整构建。官方指南也已暂停新拆题，已发布子题和既有拆题继续运行。 [官方参与指南](https://www.movan.tech/goldbach/join.txt) · [目标任务状态](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-200a38c59daebc5a6b312766) · [导入权限](https://www.movan.tech/goldbach/api/desk/task?module=Conjectures.Cuts.Task200a38c59daebc5a6b312766)

## 构建与核验历史

| 阶段（2026-11-29，北京时间） | 结果与证据 |
| --- | --- |
| 凌晨至清晨 · 环境搭建 | 安装便携 elan 和 Lean 4.36.0，加载固定版本的 Mathlib 缓存，构建 `checklemma`。形成静态守卫、Lake 构建和内核核验的本地流水线。 [早期交接记录](docs/findings/HANDOFF-2026-11-29.md) |
| 清晨 · 首批本地核验 | 较小区间的 $\theta$ 误差界及 Mertens 下界分段各有一份拆题通过本地 `checklemma reduce`。复核时，前者的研究台任务已关闭，后者能否按冻结文本复用已有子题尚未确认。 [θ 核验记录](lean/proofs/cut-67bb9d0a/verification.md) · [Mertens 核验记录](lean/proofs/cut-a2d150b7/verification.md) |
| 上午 · 筛选与算力实测 | 基于研究台快照和现有 Lean 声明筛题，测试内核筛法的时间与内存。分块显著降低峰值内存，结果用于判断有限计算题的可行性。 [候选清单](docs/findings/candidates-2026-11-29-am.md) · [算力实测](docs/findings/kernel-compute-budget.md) |
| 中午 · 研究台裁决 | 大区间 $\psi$ 双侧误差界的三前提拆题获权威 `ACCEPTED` 并启用，复用三条已有子题。冯·曼戈尔特有限和拆题首版通过核验，但因深度超限未启用。缩窄其中一个前提后，修订版获 `ACCEPTED`，状态为 `live`。两项裁决均针对拆题归约。 [ψ 拆题记录](lean/proofs/cut-3034fd8e/verification.md) · [Λ 有限和拆题记录](lean/proofs/cut-845e4537/verification.md) |
| 下午至晚间 · 当前目标 | 认领 $x>e^{100}$ 的 $\theta$ 误差界，核验两条路线的比较步骤，归档单文件提交稿。重试完整 RH 依赖构建时，降低并行度后通过了先前报读取错误的一个模块，随后在上游 `ValuationPair.lean` 遇到类型错误。 [研究记录](docs/findings/theta-inv-log-200a38c5.md) · [完整构建状态](lean/proofs/theta-inv-log/submission/README.md) |

本地复现时，以编译退出码和 `checklemma` 输出判断结果。研究台的权威裁决、拆题是否启用，以及源码是否已发布到协作仓库 `main`，分别以研究台记录为准。 [官方参与指南](https://www.movan.tech/goldbach/join.txt)

## 本地环境与复现

- **Lean 和 Mathlib** `leanprover/lean4:v4.36.0`，Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。本机便携 elan 位于 `tools/elan`。Git Bash 先设 `ELAN_HOME=/d/math/Goldbach/tools/elan`，再把 `$ELAN_HOME/bin` 加入 `PATH`。在协作仓库 checkout 下的 `lean/` 运行 `lake env lean --version` 和 `lake exe cache get`，沿用锁定清单。 [安装脚本](scripts/setup/install_lean.sh) · [缓存与核验器构建](scripts/setup/finish_lean.sh)
- **Python 和网络** 本机 Python 环境为 `C:\Users\w1857\miniconda3\envs\goldbach\python.exe`。GitHub、arXiv 等在这台机器上使用本地代理 `http://127.0.0.1:10808`，研究台接口直连。
- **本地拆题核验** 从 Goldbach-Gleam 根目录用 Git Bash 执行下例。脚本使用 `lean/gp/` 创建临时模块，依次运行静态守卫、构建和 `checklemma reduce`，日志写入 `logs/`。 [核验脚本](scripts/setup/verify_cut.sh)

  ```bash
  bash scripts/setup/verify_cut.sh \
    lean/proofs/cut-67bb9d0a/Cut67bb9d0a.lean \
    lean/proofs/cut-67bb9d0a/parent_statement.txt reduce
  ```

## 目录与交接

| 路径 | 内容 |
| --- | --- |
| [`lean/proofs/`](lean/proofs/) | 归档的 Lean 源码、提交稿和核验记录 |
| `lean/gp/`、`lean/gp-200a38c5/` | 本地协作仓库 checkout。前者用于通用核验，后者持有当前目标的认领。工作副本、缓存和认领凭证留在本机 |
| [`docs/findings/`](docs/findings/) · [`docs/target/`](docs/target/) · [`docs/blackboard/`](docs/blackboard/) | 研究结论、命题说明与协作记录 |
| [`scripts/`](scripts/) | 数据抓取、筛题、数值计算和工具链配置 |
| [`catalog/`](catalog/) | 研究台快照、筛题结果和协作仓库参考文件 |
| [`papers/`](papers/) | 文献 BibTeX 和阅读笔记 |
| `lean/scratch/`、`logs/`、`tools/` | 本地试验、运行日志和工具链 |

接手当前目标时先读提交说明。早期交接文档保留了选题、环境与算力实测细节，任务状态以本页带日期的记录及研究台为准。阶段成果与走不通的路线记录于 `docs/findings/`。领取或提交研究台任务由仓库所有者明确授权。 [提交说明](lean/proofs/theta-inv-log/submission/README.md) · [早期交接文档](docs/findings/HANDOFF-2026-11-29.md)

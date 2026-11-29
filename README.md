# 目录结构

| 目录 | 内容 |
|---|---|
| `docs/target/` | 待证命题的阐述（每条命题一个 markdown） |
| `docs/findings/` | 阶段性成果、数学推导、走不通的路（每个主题一个 markdown） |
| `docs/blackboard/` | 子 agent 协作黑板：分派、进展日志 |
| `scripts/fetch/` | 抓取程序：研究台接口、论文下载 |
| `scripts/screen/` | 任务筛选流水线：取命题、建索引、与定理库比对、逐对 diff |
| `scripts/compute/` | 数值实验脚本（用项目虚拟环境的 Python 运行） |
| `scripts/setup/` | Lean 工具链安装脚本 |
| `catalog/screening/` | 筛选结果：定理库索引、相似度、diff、人工复核用的清单 |
| `catalog/snapshots/` | 研究台接口的原始快照（任务详情、验证记录等，可随时用 `scripts/fetch/` 重新抓取） |
| `catalog/reference/` | 协作仓库的参考文件：命题登记表 `gaps.json`、贡献指南、参与指南、路线图 |
| `papers/` | 文献：`references.bib`，以及按 arXiv 号存放的原文与笔记 |
| `lean/gp/` | 协作仓库的专用工作克隆（含 Mathlib 缓存；体积大，不入版本库） |
| `lean/proofs/` | 证明工作稿与核验日志 |
| `lean/scratch/` | 临时试验用的 Lean 文件 |
| `logs/` | 安装、下载、核验的日志 |
| `tools/` | 本地工具链（elan、Lean 工具链；不入版本库） |

## 交接

换 harness 或换人接手时，先读 [`docs/findings/HANDOFF-2026-11-29.md`](docs/findings/HANDOFF-2026-11-29.md)：
目标与硬约束、环境、研究台机制与陷阱、已完成的工作、候选命题、算力实测、未核实事项都在那一份里。

## 环境

- **Lean**：便携安装在 `tools/elan`，版本 4.36.0（协作仓库锁定的版本）。Git Bash 里已通过 `~/.bashrc`
  自动加入 `PATH`；其它终端先执行 `export PATH="/d/math/Goldbach/tools/elan/bin:$PATH"`。
  `lake` 只能在带 `lean-toolchain` 文件的目录（例如 `lean/gp/lean`）下使用。安装脚本：
  `scripts/setup/install_lean.sh`、`scripts/setup/finish_lean.sh`。
- **核验一个拆题证明**（静态守卫 → 构建 → 核验器 `checklemma`，约 3 分钟；不领取、不提交）：

  ```bash
  cd /d/math/Goldbach && bash scripts/setup/verify_cut.sh <证明.lean> <父题命题.txt> reduce
  ```
- **Python**：项目虚拟环境 `C:\Users\w1857\miniconda3\envs\goldbach\python.exe`。
- **网络**：GitHub、arXiv 等经本地代理 `http://127.0.0.1:10808`（环境变量 `HTTPS_PROXY`）；
  研究台 `www.goldbach.tech` 直连。

## 约定

- 不在研究台上领取或提交任何任务，除非仓库所有者明确指示。
- 阶段性成果与走不通的路都写入 `docs/findings/` 并提交。

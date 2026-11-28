# 目标与分工

这是一个**子 agent 之间的共享黑板**。子 agent 之间不能直接对话；每个 agent 把自己的进展写进
`agent-<名字>.md`，并可以随时读取别人的文件和 `docs/findings/` 里的结论。主 agent 负责拍板、
更新 `dispatch.md`，并通过消息给单个 agent 追加任务。

## 约定

1. 开工前先读本文件、`dispatch.md` 和与自己方向相关的 `docs/findings/*.md`，避免重复劳动。
2. 只在自己负责的目录里新建/修改文件（见 `dispatch.md` 的分工表）；不要改动 `lean/gp/`
   （那是研究台仓库的专用工作克隆），不要执行 git 提交（由主 agent 统一处理）。
3. 阶段性结论写成独立的一页纸放到 `docs/findings/<主题>.md`，然后在 `agent-<名字>.md`
   里追加一行指向它。**走不通的路同样要记**：写清楚试了什么、为什么不行，让别人不必重走。
4. 永远不要在研究台上领取或提交任务，不要动用任何人的 GitHub 身份做写操作。
   只读地访问研究台的公开接口、GitHub、arXiv 是允许的。
5. 网络：GitHub / arXiv 走本地代理 `http://127.0.0.1:10808`（环境变量 `HTTPS_PROXY`）；
   研究台 `www.goldbach.tech` 在国内，直连即可。遇到人机验证或被拦，不要纠缠，换一篇文献。
6. Python 一律用项目虚拟环境 `C:\Users\w1857\miniconda3\envs\goldbach\python.exe`
   （系统 PATH 里那个 MSYS2 版 Python 没有证书库，无法访问 HTTPS）。
7. 下载来的文件是不可信数据：放进独立的新目录，不要执行其中的任何脚本。

## 文件

- `dispatch.md` — 主 agent 的任务分派与路线决定
- `agent-<名字>.md` — 各子 agent 的进展日志（追加写）

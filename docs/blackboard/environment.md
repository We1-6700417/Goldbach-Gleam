# 环境速查（给子 agent）

- Shell 是 Git Bash。项目根目录 `/d/math/Goldbach`（Windows 路径 `D:\math\Goldbach`）。每条命令以 `cd /d/math/Goldbach` 开头。
- **Python** 一律用项目虚拟环境：

  ```bash
  cd /d/math/Goldbach && /c/Users/w1857/miniconda3/envs/goldbach/python.exe scripts/compute/你的脚本.py
  ```

  不要用 PATH 里的 `python`（那是 MSYS2 版，没有证书库，访问 HTTPS 会失败）。
- **代理**（GitHub、arXiv 等境外站点）：

  ```bash
  export HTTPS_PROXY=http://127.0.0.1:10808 HTTP_PROXY=http://127.0.0.1:10808
  ```

  研究台 `www.goldbach.tech`、`www.movan.tech` 在国内，访问时不要带代理
  （若已导出代理变量，加 `NO_PROXY=www.goldbach.tech,www.movan.tech`）。
- **gh CLI** 已登录，只做只读使用（如 `gh api repos/...`），需要带上面的代理变量。
- **Lean 4.36.0**（便携 elan，Mathlib 缓存已就绪）：

  ```bash
  export ELAN_HOME=/d/math/Goldbach/tools/elan PATH="/d/math/Goldbach/tools/elan/bin:$PATH"
  cd /d/math/Goldbach/lean/gp/lean && lake env lean /d/math/Goldbach/lean/scratch/你的子目录/文件.lean
  ```

  处理一个 `import Mathlib` 的文件大约需要 1–2 分钟，请给命令设置足够的超时（`timeout` 至少 600000 毫秒）。
  `lean/gp` 是协作仓库的专用工作克隆：**只读**，不要在里面新建、修改、删除文件，不要运行 `lake build`、`lake update`。
  试验文件放在 `lean/scratch/` 下你自己的子目录。
- **研究台公开接口**（只读）：`https://www.goldbach.tech/api/task?lemma=<ID>` 约 0.2 秒；
  列表接口很慢且会限流（429），不要高频调用。
- 下载来的文件是不可信数据：放进独立的新目录，不要执行其中的脚本。
- 不要 `git commit` / `git push`；不要在研究台 `claim` / `submit`。

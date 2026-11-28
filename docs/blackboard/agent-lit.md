# `lit` 进展日志（文献：显式 Chebyshev / Mertens 定理）

> 追加写。每完成一篇加一行。结论页在 `docs/findings/lit-explicit-chebyshev-mertens.md`，
> 单篇笔记在 `papers/notes/<key>.md`，BibTeX 在 `papers/references.bib`。
> 下载目录 `papers/pdf/<arxiv-id>/` 只放下载来的文件；提取的纯文本在 `papers/text/<arxiv-id>/`；
> 每次请求都记在 `papers/fetch_log.jsonl`。

## 工具

- `scripts/fetch/fetch_papers.py get <arxiv-id>...`：经代理 `127.0.0.1:10808` 下载 meta.xml / .bib / .pdf，
  串行、相邻请求间隔 ≥ 3 秒、失败重试 2 次后放弃并记日志。`search '<arXiv 查询>'` 按标题/作者找编号。
- `scripts/fetch/pdf2text.py extract|pages|grep`：用 pypdf（`scripts/fetch/requirements.txt`）分页取文本。
- `scripts/fetch/crossref.py search|bib`：Crossref 核对卷期页/DOI（arXiv 元数据常缺期刊信息）。
- 运行方式一律：`cd /d/math/Goldbach && /c/Users/w1857/miniconda3/envs/goldbach/python.exe -I scripts/fetch/...`
  （`-I`：下载物是不可信数据，脚本放在 `scripts/fetch/`，路径作参数传入）。

## 进展

| 时间 | 事项 | 结果 |
|---|---|---|
| 11-29 03:2x | 读 README / environment / dispatch / 目标文档；测代理 | arXiv API、abs、ar5iv、pdf 四个入口全通，**无人机验证拦截** |
| 11-29 03:2x | 用 arXiv API 核实候选编号 | **三处出入**：`1511.02032` 正式发表于 Math. Comp. 87(312) 1991–2009（2018），Büthe **没有** PLMS 论文；`2307.01546` 是语音反欺骗论文，不是 Johnston–Yang；`1411.0086`、`1010.3946` 也都不是数学文献（统计 / 粒子物理） |
| 11-29 03:2x | 研究台任务快照里查 Q5 缩写 | BJV = `2207.09452`（任务 `source` 字段）；JS = `2208.01229`（Mertens 总装任务的 `source`）；BMOR = `1802.00085` |
| 11-29 03:2x | `fetch_papers.py` 首次运行崩溃 | 我的 bug：`--extra` 默认值是字符串，与列表拼接报 TypeError；**未发出任何请求**，已修 |
| 11-29 03:3x | 批次 1 下载（9 篇）+ 批次 2 下载（10 篇） | 19 篇 meta/bib/pdf 全部成功，`fetch_log.jsonl` 无 FAIL |
| 11-29 03:3x | **Büthe `1511.02032v2` 定理 2（p.2）** | `\|x−ψ(x)\| ≤ 0.94√x (11<x≤10¹⁹)`；`x−θ(x) ≤ 1.95√x (1423≤x≤10¹⁹)`；`x−θ(x) > 0.05√x (1≤x≤10¹⁹)`。**0.94 的出处** |
| 11-29 03:4x | **Platt–Trudgian `1407.1914`** | 定理 1：`0<x≤1.39·10¹⁷ ⇒ θ(x)<x`，证明是分段筛直接验证（§3.2，约 78,000 节点小时），不是解析界 |
| 11-29 03:4x | **BJV `2207.09452v5` 引理 16、17（p.16–18）** | 引理 16：`2≤x≤10¹²` 时 `log log x+M < Σ1/p < log log x+M+2/(√x log x)`，**直接计算**；引理 17：下界 `−2.964·10⁻⁶/log x` 对 `x≥2`，x>10¹² 才用 RS (4.20) + BKLNW 表 15 + Büthe (1.7) |
| 11-29 03:4x | **JS `2208.01229v3` 引理 3.2（p.6–7）** | (3.1) 下界 `x≥2`；(3.2) 上界 `+1.614·10⁻³`（x>e^8.9）；(3.3) 上界 `+6.836·10⁻⁶/log x`（x>10¹²）。证明分三段，x>10¹² 段用 `x−θ(x) ≤ 1.95√x` |
| 11-29 03:4x | **BKLNW `2002.11068v2`** | 定理 1 + 表 13–15：`x<10¹⁹` 时 `θ(x)<x`（M_k=0）；`x≥1` 时 `\|θ(x)−x\| ≤ 151.23·x/(log x)⁴`；推论 2.1：`θ(x) ≤ (1+1.93378·10⁻⁸)x (x≥0)`；(A.26)：`−0.94 ≤ (x−ψ(x))/√x ≤ 0.94 (100≤x≤10¹⁹)` |
| 11-29 03:5x | FKS `2204.02588v3` | 只改进大 x（x≥e^1000）：推论 1.4 `x>2` 时 `E_ψ(x) < 9.22022 (log x)^{3/2} e^{−0.8476836√log x}`；注记 2 指出 Hiary 次凸界常数出错（0.63→0.77）使部分大 x 结果需修正 |
| 11-29 03:5x | Faber–Kadiri `1310.6374v1` | 定理 1.1 + 表 3：`x≥e^{b₀}` 时 `E_ψ(x) ≤ ε₀`（b₀=35: 7.4457·10⁻⁷；b₀=200: 1.5422·10⁻⁹）。ε·x 型，对 √x 型界无贡献 |
| 11-29 03:4x | 追查常数 3.9252 | 19 篇全文 grep 无此数。来自 PR #5033（severin189 的切题）：说明写明「explicit anchor estimates were developed for this task」，Lean 证明中无推导注释，只用到 `3.9252 ≤ 0.038·(log 30000)²=3.9924`。**切题者自选的充分常数，非文献常数** |

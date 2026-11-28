# 核验记录：`L-goldbach-cut-a2d150b759fafe53121927d1` 的拆题证明

核验日期 2026-11-29 07:36。环境同 `../cut-67bb9d0a/verification.md`。
文件：`CutA2d150b7.lean`（2568 字节，15 行）。

| 核验项 | 方法 | 结果 |
|---|---|---|
| 静态守卫 | `tools/goldbach.py` 的 `local_check_proof` | `GUARD OK` |
| 构建 | `lake build +<临时模块> +ResearchSupport.Defs` | 成功，约 40 秒 |
| 核验器 | `lake env .lake/build/bin/checklemma <模块> parent_statement.txt reduce` | `ACCEPTED (reduce)`；公理 `[propext, Classical.choice, Quot.sound]` |
| 冻结命题 | `parent_statement.txt` 取自任务快照的 `statement` 字段 | 一致 |

一条命令重跑：

```bash
cd /d/math/Goldbach && bash scripts/setup/verify_cut.sh \
  lean/proofs/cut-a2d150b7/CutA2d150b7.lean lean/proofs/cut-a2d150b7/parent_statement.txt reduce
```

## 说明

- 这是**衔接型**拆题，没有新的数学内容：把 Mertens 下界在 (e¹⁰, 10¹²] 上的断言拆成它在
  (e¹⁰, 10⁸] 与 (10⁸, 10¹²] 两段上的断言。两条子前提分别就是研究台上已存在的开放任务
  `L-goldbach-cut-0d103f7613c56f2a65585c63` 与 `L-goldbach-cut-45d648a90cb7e15a0716df28`，
  核验器打印出的子命题与它们的冻结文本相同，所以不会新增子题。上界一侧的对称衔接
  （`cut-f5982222…` 由 `cut-298ca154…` 与 `cut-af2b1075…` 组成）研究台上已经有了。
- 写法上的一个要点：任务命题以 `have x1 : ℝ := M₀` 开头，这个 `have` 在证明里算一个绑定，
  `intro` 要多引入一个名字；两条前提要先改写成普通的全称命题（`have h1' : … := h1`）才能应用。
- 任务状态（07:30 查询）：父任务 `cut-a2d150b7…` 未解决、开放领取、尚无拆题。
- **没有执行** `claim` 或 `submit`。本地核验不是研究台的正式裁决。

# 切比雪夫 ψ 函数双侧误差界的区间衔接

目标任务 `L-goldbach-cut-3034fd8e483ce423767f8842` 要求在 $[10^{15},10^{19}]$ 上证明 $|\psi(x)-x|\le 0.94\sqrt{x}$。本文件夹的 Lean 定理把该任务归约到下列三条研究台命题。

| 次序 | 子任务 | 误差与区间 |
|---|---|---|
| 1 | `L-goldbach-cut-e0184e7f409fd5939210ad12` | $\psi(x)-x\le 0.94\sqrt{x}$，$[10^{15},10^{17}]$ |
| 2 | `L-goldbach-cut-fb1d3b3602e949b7d39cc64c` | $\psi(x)-x\le 0.94\sqrt{x}$，$[10^{17},10^{19}]$ |
| 3 | `L-goldbach-cut-f6cbb0302d163f2812cd76cc` | $x-\psi(x)\le 0.94\sqrt{x}$，$[10^{14},10^{19}]$ |

用 `abs_le.mpr` 拆开目标的绝对值。上侧按 $x\le 10^{17}$ 分段，下侧用包含目标区间的第三条前提。

## 核验方法

使用协作仓库固定的 Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 和 `checklemma`。从项目根目录重跑。

```bash
bash scripts/setup/verify_cut.sh lean/proofs/cut-3034fd8e/Cut3034fd8e.lean lean/proofs/cut-3034fd8e/parent_statement.txt reduce
```

## 核验结果

- 研究台静态守卫与 `lake build` 均通过。
- `checklemma reduce` 给出 `ACCEPTED (reduce)`，在内核重新检查证明。记录的公理为 `Quot.sound`、`propext` 和 `Classical.choice`。
- 三条 `CHILD` 输出依上表顺序与 `catalog/snapshots/live-2026-11-29-0847/` 中对应冻结命题的 `statement` 逐 UTF-8 字节相等。保存的父题命题正文同样匹配。

详见 [核验日志](verify_cut.log)。Git Bash 在当前沙箱中启动失败，本次以 PowerShell 依次运行相同的守卫、构建和核验命令。构建后提前移除了临时 `.lean` 模块，外层 PowerShell 的重复清理触发了退出错误。核验器自身已经输出 `ACCEPTED (reduce)`，日志保留了它的完整输出。

## 研究台裁决

2026-11-29，正式模块 `Conjectures.Cuts.Cutae837e0af3d96b8a4f9d6617` 通过 KProof 快速通道提交，并得到权威 Lean 核验的 `ACCEPTED` 裁决。公开拆题 `1795923253589849` 已启用，三条子题均复用了上表的原任务 ID。双侧原命题仍由三条单侧子题负责闭合。 [研究台任务](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-3034fd8e483ce423767f8842)

截至北京时间 11:51，研究台显示证明源码正在发布。协作仓库 `main` 尚未出现正式模块。11:49–11:50 已发布的八笔核验提交，从研究台登记到 GitHub 提交的时间差约为 185–187 分钟。 [样本首笔](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/43effe8e) · [样本末笔](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/133df241)

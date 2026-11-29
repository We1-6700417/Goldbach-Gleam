# 冯·曼戈尔特有限和的 ψ 误差界归约

任务 `L-goldbach-cut-845e45376bef9f780647ba13` 要求对 $8\cdot10^9\le n\le5\cdot10^{10}$ 的整数证明 $|\sum_{k=0}^n\Lambda(k)-n|\le0.94\sqrt n$。用 `Chebyshev.psi_eq_sum_Icc` 和 `Nat.floor_natCast` 将有限和改写为 $\psi(n)$，再比较 $n$ 与 $10^{10}$。

| 次序 | 已有子题 | 实数区间 |
| --- | --- | --- |
| 1 | `L-goldbach-cut-0591a6f08ab0a403450af054` | $[10^6,10^{10}]$ |
| 2 | `L-goldbach-cut-006e54c2a983d9b0016ea6f6` | $[10^{10},10^{12}]$ |

第二条取原筛选清单中 $[10^{10},10^{14}]$ 的较短已有子题，已覆盖目标区间的后半段。归约允许两个子题各自使用已登记的证明路线。

## 首次方案的核验与深度限制

协作仓库固定 Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。正式模块 `Conjectures.Cuts.Cut2a0aae6a1a8e72500bd88562` 通过静态守卫、`lake build` 和 `checklemma reduce`。核验器仅报告 `propext`、`Classical.choice`、`Quot.sound`，输出的两条子命题均与研究台对应任务的冻结文本逐 UTF-8 字节相同。 [核验日志](verify_cut.log)

研究台对首次提交给出权威 `ACCEPTED`，但公开拆题 `1795925173669011` 标记为 `surplus`，原因为 `cut_depth_limit`。父任务深度为 4。平台采用新边时，会把父任务深度、新增的一条边和从子题出发的最长活跃路径相加。实测首版第一条前提的预计深度为 12。即使换成已有的 $[10^8,10^{10}]$ 子题，仍是 10。第二条已有前提的预计深度为 7。 [研究台任务](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-845e45376bef9f780647ba13) · [深度检查脚本](../../../scripts/screen/check_cut_depth.py)

从项目根目录复现归约。

```bash
bash scripts/setup/verify_cut.sh lean/proofs/cut-845e4537/Cut845e4537.lean lean/proofs/cut-845e4537/parent_statement.txt reduce
```

## 缩窄前提的修订版

把第一条实数前提缩到实际需要的 $[8\cdot10^9,10^{10}]$，研究台生成的实际 ID 为 `L-goldbach-cut-58e8d3c3fbe8538117030d77`。第二条继续复用 `L-goldbach-cut-006e54c2a983d9b0016ea6f6`。上传前核查得到的预计深度分别为 5 和 7，均在 8 层上限内。

正式模块 `Conjectures.Cuts.Cutcbf29d2b45a1ae0ee521822e` 通过静态守卫、Lean 构建和 `checklemma reduce`，提交编号为 `53bf2915b95fca64c27436804e350d24c57381c1`。 [修订版源码](Cut845e4537Narrow.lean) · [本地核验日志](verify_cut_narrow.log)
## 最终权威裁决

2026-11-29 北京时间 12:52 复核，提交 `53bf2915b95fca64c27436804e350d24c57381c1` 已获权威净室 Lean 核验 `ACCEPTED`。研究台拆题 `1795925968666356` 的状态为 `live`，实际挂接的两个子题与本节记录一致，拆题积分已登记。 [研究台记录](https://www.goldbach.tech/api/task?lemma=L-goldbach-cut-845e45376bef9f780647ba13)

这完成了目标任务的拆题归约。原命题的两个实数误差前提仍需分别证明；本次没有把未证前提当作已证结论。协作仓库 `main` 的源码发布由研究台在裁决后异步执行，本记录不将排队中的发布写作已完成。

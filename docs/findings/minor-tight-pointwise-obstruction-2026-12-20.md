# 补弧紧预算的逐点障碍

日期：2026-12-20

## 新的内核证书

`lean/scratch/mixed-circle/MinorTightPointwiseObstruction.lean` 已用 Lean 4.36.0
编译通过，且 `#print axioms` 只保留标准的 `propext`、`Classical.choice` 和
`Quot.sound`。

证书构造一个有限模型 `f : ℕ → ℝ`，满足全部当前数值接口：

* 在长度 `width = 15·10^15` 的块中至少有
  `90,838,509,316,770` 个点满足 `-H/4 < f(j)`；
* 每个相邻差满足 `|f(j+1)-f(j)| ≤ 80H`；
* 起点满足 `f(0) ≤ -H/4`。

取 `f(0)=-H/4`，其余点取 `H` 即可满足这些条件。这个模型说明，盒平均
得到的好点数量加上当前 `80H` 的相邻变化界，逻辑上仍不能推出指定原点的
补弧下界。要闭合路线三，必须证明真正的相位加权抵消，或者得到小于约
`40.25H` 的转移预算和带余量的好点。

## 与实际系数的关系

该文件只证明现有不等式接口不足够，不声称实际 `smooth 0 n` 会取这个模型的
形状。它补充了 `MinorPhaseThreshold` 和 `NearbyPointwiseObstruction`，把紧能量
界、紧计数界和变化界放在同一个不可推出逐点结论的证书中。

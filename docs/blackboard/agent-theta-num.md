# `theta-num` 进展日志（数值：θ、ψ 的偏差在 [30000, 10⁹] 上的分布与极值）

> 追加写。结论页在 `docs/findings/theta-num-profile.md`；脚本 `scripts/compute/theta_psi_profile.py`；
> 日志 `logs/theta_psi_profile*.log`。纯 Python（项目虚拟环境），不需要 numpy，未建 `requirements.txt`。

## 工具

- `cd /d/math/Goldbach && /c/Users/w1857/miniconda3/envs/goldbach/python.exe scripts/compute/theta_psi_profile.py [LIMIT] [--scan-limit M]`
  输出 markdown 到 stdout（第 0 节是结论速览）。10⁸ 约 80 s（空闲机器）；10⁹ 主扫描约 2–3 min，内存峰值约 1.5 GB。
- 做法：埃氏筛 → 单遍扫过全部素数；θ、ψ 是阶梯函数，在相邻跳跃点之间 (x−c)/√x 递增、(c−x)/√x 递减，
  所以只需在每个素数 / 素数幂的「之前」(x→q⁻) 与「之上」(x=q) 逐一检查，再加区间端点，即覆盖**全部实数** x。
  另外对 [30000, M] 的每个整数做一次逐点扫描作独立交叉验证。

## 进展

| 时间 | 事项 | 结果 |
|---|---|---|
| 11-29 03:3x | 读 README / environment / dispatch / 目标文档；核对 Mathlib 定义 | `Chebyshev.psi x = ∑ n ≤ ⌊x⌋, Λ n`，`Chebyshev.theta x = ∑ p ≤ ⌊x⌋ 素数, log p`，与任务书定义一致 |
| 11-29 03:3x | **写脚本时踩的坑（请别人避开）** | 我先把 ψ 写成 Σ k·log p（给 p^k 加权 log p^k），得 ψ(10⁶)−θ(10⁶) = 2568.9；用恒等式 ψ = Σ_{k≥1} θ(x^{1/k}) 复算得 1102.4 才发现错了。正确的是每个 (p,k) 对贡献 **log p**（Λ(p^k) = log p）。脚本里保留了「两种算法互校」这一行，差值应为 0 |
| 11-29 03:3x | 独立校验 | 60 位 `Decimal` + 试除法，在 [30000, 10⁵] 逐整数重算：最大值与位置（32050 → 1.8123572143，32051⁻ → 1.8179146617，59797 → −0.4597838066）与脚本在全部打印位数上一致 |
| 11-29 03:3x | **Mathlib 引理常数与目标文档不符（请主 agent 注意）** | 目标文档 §3 写「初等 Chebyshev 界 ψ(t) ≤ log 4·t（`Chebyshev.psi_le_const_mul_self`）」。查 `lean/gp/lean/.lake/packages/mathlib/Mathlib/NumberTheory/Chebyshev.lean`：`psi_le_const_mul_self` 是 `ψ x ≤ (log 4 + 4) * x`（≈ 5.386 x）；`log 4 * x` 是 **θ** 的界（`theta_le_log4_mul_x`）。按 (log 4+4) 推不出 1.56√x（只得 ≈ 6.01√x，合计 ≈ 6.95√x > 3.9252）。可用的替代：`Chebyshev.psi_le (hx : 1 ≤ x) : ψ x ≤ log 4 * x + 2 * √x * log x`，配 Costa–Pereira 上界 `psi_sub_theta_le_psi_add_psi_add_psi`，得 ψ−θ ≤ B(x)，B(x)/√x 递减、B(10⁶)/√(10⁶) = 2.09788，0.94 + 2.09788 = 3.03788 < 3.9252。详见结论页 §6 |
| 11-29 03:38 | 运行到 10⁸（`logs/theta_psi_profile_1e8.log`） | 1–4 全部成立：max (x−θ)/√x = **1.83264**（x→302831⁻），max (θ−x)/√x = −0.3445；max \|ψ−x\|/√x = **0.75090**（x→36917099⁻）；max (ψ−θ)/√x = **1.12027**（x = 1109²）；log 4 不等式最小余量 453.43。整数逐点扫描与跳跃点法全部一致 |
| 11-29 03:43 | 启动 10⁹（`logs/theta_psi_profile.log`，后台） | `mertens` 的 14 进程任务同时在跑，全核负载下 CPU 降频，本次运行明显变慢；已把自己的进程降到 BelowNormal |

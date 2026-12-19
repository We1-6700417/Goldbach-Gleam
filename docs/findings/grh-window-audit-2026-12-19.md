# GRH 窗口模块审计

日期 2026-12-19

审计了以下四个文件

- `GrhWindowsWindow.lean`
- `GrhWindowsShort.lean`
- `GrhWindowsUniformTest.lean`
- `GrhWindowsThirds.lean`

## 结论

这些文件没有提供本题所需的逐点非对称窗口双素数定理。

`GrhWindowsWindow` 的最终定理是算术级数中的 von Mangoldt 差值估计。它给出某个常数 `C`，对任意模数、剩余类和区间端点有

\[
|A(q,a,v)-A(q,a,u)-(v-u)/\varphi(q)|
 \le C\sqrt v\log^2(2qv).
\]

`GrhWindowsShort` 给出立方尺度短区间中 von Mangoldt 质量的渐近下界。它没有把两个窗口中的质量卷积成素数对计数，也没有去除素数幂。

`GrhWindowsUniformTest` 是对剩余类误差的加权均匀版本。它仍是单变量算术级数估计。

`GrhWindowsThirds` 控制区间 `[X/3,2X/3]` 中的 von Mangoldt 密度，属于中心窗口。题目的第一窗口是 `(H/2,H]`，与中心窗口结构不同，第二窗口也依赖于目标 `n`。

## 对本题的影响

即使把这些结论都实例化到固定的 `H` 和 `L`，还需要一个新的二元相关性输入，把

\[
\sum_{p\in I}\Lambda(p)\Lambda(n-p)
\]

从单变量进展误差中推出逐点下界。这个步骤正是二元 Goldbach 问题的核心，现有模块没有提供。GRH 审计因此不能填补窗口配对缺口。
\n参考资料已列于 papers/grh-goldbach-window-audit.bib。其中短区间结果只保证附近存在一个 Goldbach 数，RH 平均公式也没有给出本题的逐点非对称窗口。

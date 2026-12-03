# Mertens 上界的区间拼接

`upper_above_ten13` 在 $10^{15}$ 处分段，调用两条已公开的 Lean 定理。`full_interval_iff_lower` 将原题 $10^{12}<x\le e^{100}$ 上的上界等价地归约到 $10^{12}<x\le10^{13}$ 上的同一上界。[中间区间](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean#L16026) · [高区间](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task0bd618e7ccb28ef21fdf6501.lean#L339)

已用 Lean 4.36.0 将两条公开定理的原始类型作为局部假设，核验拼接及其对原题冻结陈述的推导。该核验只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

使用真实上游模块复核时，从协作仓库上述提交的 `lean` 目录运行以下命令。将路径替换为本文件夹中 Lean 文件的绝对路径。

```powershell
lake build +Conjectures.Cuts.Task7beeddf299b6c1a134d9ee3f +Conjectures.Cuts.Task0bd618e7ccb28ef21fdf6501
lake env lean 'D:\math\Goldbach\lean\proofs\mertens-upper\MertensUpperAssembly.lean'
```

## 低区间的整数归约

对于 $10^{12}<x\le10^{13}$，取 $n=\lceil x\rceil-1$。原题中 $p<x$ 的素数恰好是 $p\le n$ 的素数，且 $10^{12}\le n<10^{13}$。在整数处应用含端点的 Mertens 转移，再用 $\log\log x+6.836\times10^{-6}/\log x$ 的单调性得到实数处的上界。[整数归约](./MertensIntegerReduction.lean)

Lean 4.36.0 已核验整数归约，并在本地将它接到实际的 RH 转移定理。接合定理以 RH 和整数上的 $\psi(n)-n\le6.836\times10^{-6}n-1.12\sqrt n$ 为前提。公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

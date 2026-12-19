# 主弧模型误差的显式预算

`lean/scratch/mixed-circle/MajorArcErrorBudget.lean` 已在 Lean 4.36.0 下通过内核核验。它把模型误差写成一个可直接检查的条件。

若某个实数模型 `model(n)` 满足

```text
model(n) <= (29/40) H = 0.725 H,
|coeff(M(105),n) - model(n)| < H/200 = 0.005 H,
```

则可推出

```text
coeff(M(105),n) < 0.73 H.
```

结合 `MajorArcPairBudget.signed_of_model73_and_pairs277`，再加上

```text
pairs(n).card >= 277000000000000,
```

即可得到原目标。这个定理把主弧路线的剩余数值任务细化为一个模型上界和半个百分点的逐点误差。

三个初始探针遗漏了很多整除类型。[真实主弧的逐点估计](major105.md) 已在纸面上将误差压到 `0.003H` 以下，但 `L+2` 处真实主弧系数大于 `1.58H`。所以上面两个条件无法同时覆盖全区间。

`Major105ResidueBridge.lean` 给出了按 \(3,5,7\) 整除类型分层的替代预算。它
仍然需要每个类型的真实主弧上界和真实窗口配对数，不能把模型表格直接当成
这两个输入。

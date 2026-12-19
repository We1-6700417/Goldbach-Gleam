# Windowed Goldbach Euler-product audit

日期 2026-12-19。

## 结论

近期一篇题为 *A Sieve-Theoretic Reformulation of the Goldbach Conjecture* 的预印本声称，对中心对称窗口可以得到双 Euler 乘积型的 Goldbach 下界。它不能直接用于本题的窗口

```text
I = (H/2,H],       J = [L-H, C-H/2-1].
```

更重要的是，预印本自己在摘要和结论中把“所有充分大偶数的 Goldbach 正性”降为短区间 Bombieri–Vinogradov 型假设，说明 Euler 乘积本身没有完成逐点素数配对输入。[预印本](https://www.researchgate.net/publication/397440974_A_Sieve-Theoretic_Reformulation_of_the_Goldbach_Conjecture)

## 1. 题目窗口不是中心对称窗口

写目标整数为 `N`，令 `x=N/2`，并把

```text
p = x + m,  q = x - m.
```

题目要求 `p ∈ I`，所以

```text
H/2 - x < m ≤ H - x.
```

这是长度 `H/2` 的平移区间。对 `N ∈ [L,C]`，它位于负半轴，且

```text
N=L:  m/N ∈ (-0.3666..., -0.2331...)
N=C:  m/N ∈ [-0.375, -0.25].
```

预印本的定理使用 `|m| ≤ αx` 的中心对称窗口和窗口单调性。中心窗口包含题目区间，却不能由总数下界推出这个平移子区间的下界。需要一个针对平移区间 `m ∈ [H/2-x,H-x]` 的新定理，或对每个平移子区间的均匀分布估计。

## 2. 预印本中的逐点 Euler 因子断言存在直接逻辑障碍

其公式 (77) 声称对每个偏移量有

```text
1_{x-m and x+m both prime} >= S_-(x,m) S_+(x,m),
```

其中右边是严格正的 Euler 乘积。逐点解释下该断言不可能成立。取 `x=10,m=1`，则 `x-m=9` 合数，而 `x+m=11` 为素数，所以左边为 0，右边的有限 Euler 乘积仍为正。

此障碍已由 Lean 证书
`lean/scratch/mixed-circle/WindowSievePointwiseObstruction.lean`
形式化。其定理 `no_positive_pointwise_prime_pair_floor` 证明，任何正数 `c` 都不可能满足

```text
∀ m, 1_{Prime (10-m) ∧ Prime (10+m)} ≥ c.
```

因此，即使把 Euler 乘积作为一个局部密度，它也不能未经额外平均化或 remainder 控制而变成逐点素数指标下界。

## 3. 奇偶性与筛级别

预印本将排除小素数后的局部剩余比例直接乘成正的双 Euler 乘积，并称在 `z ≍ √N` 时“避开”奇偶障碍。标准线性筛只能在低于质数强制阈值并带有足够的 level-of-distribution 余量时给出非平凡下界。达到 `z ≍ √N` 后，局部密度乘积不等于实际素数对计数，仍需要短区间分布或圆法的二元相关估计。预印本结尾明确把这一额外输入列为 SI–BV 条件。

参考资料 `papers/windowed-goldbach-sieve.bib` 收录了该预印本和 Halupczok 的短区间 Goldbach 论文。Halupczok 的结果是三元或几乎素数的短区间结果，不能提供本题的二元指定窗口下界。

## 4. 对本题的可复用结论

可安全提取的只有局部乘积和窗口几何的启发式模型。不能提取

```text
pairs(n).card >= 277000000000000
```

或任何对所有 `L ≤ n ≤ C` 的二元素数对下界。要把这条路线接入 `PairBudgetGeneral`，仍需要一条新的逐点平移窗口 SI–BV/圆法定理，并且其误差必须达到联合预算文档中给出的规模。

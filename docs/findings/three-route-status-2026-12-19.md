# 三路线推进状态

## 已验证的共同约化

对 `n ∈ [L,C]`，Lean 证书 `MixedOrthogonality.lean` 给出

\[
  \operatorname{signed}(n)=\operatorname{mass}(n)-\operatorname{coeff}(M(105),n).
\]

因此目标等价于

\[
  \operatorname{coeff}(M(105),n)-H/4<\operatorname{mass}(n).
\]

每个指定窗口素数对的权重严格位于 `1737.08` 和 `1763.35` 之间。`NecessitySmall.lean` 还证明，在主弧下界

\[
H/4\leq \operatorname{coeff}(M(105),n)
\]

成立时，原目标会推出指定非对称窗口中的真实素数对存在。

## 路线一

`FourWindowFinal.lean` 对每个目标偶数给出至少

\[
1.221\times 10^{15}
\]

个位置，使两边都至多含四个素因子。`FiveFactors.lean` 给出至少

\[
1.116\times 10^{15}
\]

个位置，使两边都至多含五个素因子。

这些都是逐点并且经过内核核验的筛法结论。它们不能推出两边都是真素数。把筛界提升到 `10^9` 需要完整高阶容斥，当前有限筛证书在这里遇到 parity problem。第一窗口和反射窗口的边缘素数计数也不能强迫交集，`IntersectionObstruction.lean` 已形式化这一点。

## 路线二

`MajorArcPairBudget.lean` 和 `MajorArcConditionalBridge.lean` 已把主弧上界与素数对数量的数值条件精确接合。一个可用的条件闭环是

\[
\operatorname{coeff}(M(105),n)<0.73H,
\qquad
\#\operatorname{pairs}(n)\geq 277000000000000.
\]

现有绝对值能量估计只有 `117H`，紧能量估计也无法直接给出所需的主弧上界。更接近本题的 `FiniteMajorFixedModelBounds` 需要同时满足

\[
n\geq 4\cdot 10^{18},\qquad 30\mid n.
\]

`MajorDomainGap.lean` 严格证明这组输入在目标区间为空。目标区间内满足第一条件的唯一端点是 `4·10^18`，它不被 `30` 整除。因此该模块不能提供本题的逐点主弧估计。

## 路线三

`MinorTightCount.lean` 使用精确 Parseval 能量证明

\[
|\operatorname{smooth}(k,n)|\leq 40H\,(1/3)^k.
\]

盒平均随后给出一个平移块中至少

\[
90\,838\,509\,316\,770
\]

个位置满足补弧下界 `-H/4`。这严格增强了原来约 `2.96·10^13` 的块内数量结论。

`MinorTightVariation.lean` 还证明任意偶平移满足

\[
|\operatorname{smooth}(0,n+2q)-\operatorname{smooth}(0,n)|\leq 80H.
\]

但从邻点转回原点需要邻点至少大于 `-H/4+80H`，而紧能量上界只给出 `smooth(0,m)≤40H`。因此三角不等式不能完成逐点传递。这里缺少真正的逐弧相位抵消估计。

## 当前结论

三条路线都已经产生了内核核验的局部结果，并且它们可以组成条件性闭环。原命题仍然缺少以下至少一项

1. 每个目标偶数的指定非对称窗口真实素数对下界。
2. 对同一目标偶数的逐点主弧上界以及足够的素数对下界。
3. 不依赖邻点传递的逐点补弧相位抵消估计。

官方目标文件保持未修改，当前没有提交 `sorry`、新公理或未经核验的证明。

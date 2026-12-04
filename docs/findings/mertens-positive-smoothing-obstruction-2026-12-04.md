# 正向平滑与零点绝对值尾项的下限

在 $x=10^{12}$，本题需要 $(\psi(x)-x)/\sqrt{x}\le5.716$。若继续复用公开的 10,142 个零点包围区间，对其余零点逐项取绝对值，则任意非负的正向平滑核都需要至少 $9.405736044318$ 的归一化预算。换用不同的指数或均匀平滑参数无法补足这个缺口。[公开零点包围区间和三角函数表](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean)

设 $\mu$ 为 $[0,\infty)$ 上的概率测度，且 $b=\int(e^u-1)\,d\mu(u)<\infty$。对 $\rho=\tfrac12+i\gamma$，令 $K(\rho)=\int e^{\rho u}\,d\mu(u)$。由 $e^{\rho u}-1=\int_0^u\rho e^{\rho v}\,dv$ 得到

$$
\left|\frac{K(\rho)}{\rho}-\frac1\rho\right|\le b.
$$

主项移动的归一化代价为 $\sqrt{x}\,b$。每对共轭零点的带相位实部最多因平滑降低 $2b$，绝对值也最多降低 $2b$。因此，对任意 $B$ 满足 $2N(B)\le\sqrt{x}$，代价足以抵消高度 $B$ 以下的全部潜在降低。设 $S_0=-2\sum_{\rho\in H}\operatorname{Re}(x^{i\gamma}/\rho)$，其中 $H$ 是已有证书保证的正虚部零点集合，都在高度 $T\le B$ 以下。则所述估计的归一化上界至少为

$$
S_0+2\sum_{T<\gamma\le B}\frac1{|\rho|},
$$

这里省去了 $B$ 以上的非负绝对值项。标准显式公式的常数项和平凡零点项合计至多向下修正 $2/\sqrt{x}$。把有限的带相位项、绝对值项和移动代价组合起来的比较已通过 Lean 4.36.0 核验，公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。此比较适用于用绝对值估计未知尾项的非负正向平滑。[Lean 引理](../../lean/proofs/mertens-upper/MertensSmoothingObstruction.lean) · [标准显式公式](https://arxiv.org/html/1511.02032v2#S3)

## 整数复算

取 $T=10^4$、$B=300000$。Hasanalizade–Shen–Wong 的推论 1.2 在该高度范围给出误差小于 12 的零点计数公式。使用已有定点对数算法计算这个公式的包围，得到 $N(B)\le466669$。将 $(T,B]$ 分段，对每段用零点个数的下界乘以每个共轭对的最小权重，再向下取整。下界为 $9.524385238937$。从公开的正余弦整数表、零点位置包围和有向定点对数得到 $S_0\ge-0.118649194619$。这个结果是引用文献计数界的外部整数复算，数值部分尚未在 Lean 重放。[零点计数原文](https://arxiv.org/pdf/2107.06506#page=2) · [定点对数](../../lean/proofs/mertens-upper/PsiFixedLog.lean) · [复算程序](../../scripts/compute/mertens_smoothing_obstruction.py)

```powershell
python scripts/compute/mertens_smoothing_obstruction.py lean/gp-7e2611df/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean
```

零点计数公式的题录保存在单独的 BibTeX 文件中。[参考文献](../../papers/mertens-smoothing-obstruction-2026-12-04.bib)

可加 `--ordinates catalog/snapshots/mertens-zero-data/zeros6` 试算更高截断点。用这批中心值计算的浮点预估在高度 40,000 时为 6.173991，在 50,000 时为 5.560557，分别涉及 49,395 和 63,519 个正虚部零点。若按每个包围区间两端各算一次 Riemann–Siegel 主和，50,000 对应约 781 万个余弦项。10,000 对应约 56 万项。后一截断点 50,000 处还需校验零点位置、实际平滑误差和全区间覆盖。[Odlyzko 零点表](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)

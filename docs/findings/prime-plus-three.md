# 对每个目标证明素数加至多三个素因子的表示下界

对每个目标偶数 \(n\) 令 \(G_{1,3}(n)\) 为所有素数 \(x\in I\)，满足 \(q=n-x\) 无平方因子、没有不超过 29 的素因子、\(\Omega(q)\le3\)。这里 \(\Omega\) 按重数计。反射保证 \(q\in J\)。本页的纸面下界为

\[
 |G_{1,3}(n)|\ge23\,480\,868\,456\,244,\qquad
 \sum_{x\in G_{1,3}(n)}\log x\log q>0.04142H.
\]

[上一版](prime-plus-four.md)直接对整个第一窗的两端估值，三因子参数给出负的下界。本次在第一窗内部按对数坐标做卷积，对平滑权直接用显式公式。平滑损失在所有模数下相同，算术级数的相对误差从 \(2.2\cdot10^{-6}d\) 降到 \(2.2\cdot10^{-7}d\)。第一项须为真素数。第二项仍可能为两个或三个素数的乘积。

[Python 证书](../../scripts/compute/prime_plus_three.py) 用整数和有理数复核常数与递推。[PrimePlusThree.lean](../../lean/scratch/mixed-circle/PrimePlusThree.lean) 在原始 \(I,J\) 上核验权重到计数的转换，包括 \(q^8\le2^{493}\)。显式公式及其文献输入、误差传播和最终数值表没有整体形式化。参考文献见 [prime-plus-three.bib](../../papers/prime-plus-three.bib)、[prime-plus-four.bib](../../papers/prime-plus-four.bib)、[major105.bib](../../papers/major105.bib)。

## 1. 平滑及其支集

令 \(X=0.71H,\ a=0.124,\ h=0.012,\ m=18\)。在实线上取 \([-a,a]\) 的指示函数与 \(m\) 个 \([-h,h]\) 上的均匀概率密度的卷积 \(g\)。对 \(t>0\) 置 \(\eta(t)=g(\log t)\)，并取 \(\eta(0)=0\)。有 \(0\le\eta\le1\)，且
\[
 \operatorname{supp}\eta(x/X)\subset [Xe^{-0.34}, Xe^{0.34}]\subset(H/2,H).
\]
用 Mellin 变换得
\[
 G(s)=\int_0^\infty\eta(t)t^{s-1}\,dt=
 \frac{2\sinh(as)}s\left(\frac{\sinh(hs)}{hs}\right)^m,\qquad
 B=XG(1)\ge2aX>0.176H.
\]
对 \(0\le\operatorname{Re}s\le1,\ t=|\operatorname{Im}s|>0\) 有
\[
 |G(s)|\le 2.03\min(a,t^{-1})\min(1,(ht)^{-m}).
\]
确实，用积分形式与双曲正弦形式分别估计，再用
\(2\cosh(a)\cosh(h)^m\le 2\exp((a^2+mh^2)/2)<2.03\)。在 \(t=0\) 用连续上界 \(2.03a\)。

## 2. 小模数的显式公式

对 \(d\le400000,\ (r,d)=1\)，写
\[
 Z(d,r)=\sum_{x\equiv r\bmod d,\ x\ \mathrm{prime}}\eta(x/X)\log x.
\]
下面证明
\[
 \left|\frac{\varphi(d)}{B}Z(d,r)-1\right|\le 2.2\cdot10^{-7}d.             \tag{1}
\]

对每个模 \(d\) 的特征取其诱导本原特征 \(\chi\)，导子 \(b\le d\)。应用 [Helfgott 引理 4.1](https://arxiv.org/pdf/1305.2897) 取 \(\delta=0\)。
\[
 \sum_j\Lambda(j)\chi(j)\eta(j/X)
 =\mathbf1_{b=1} B-\sum_\rho X^\rho G(\rho)+E,\qquad |E|\le10^5.
\]
函数为 \(C^1\) 且支集紧含于 \((1/2,2)\)。一轮卷积后对数坐标的 Lipschitz 常数至多 \(1/h\)，其余卷积不增加它，所以 \(|\eta'|\le2/h\)。将支集长度小于 2、\(\sqrt t,1/\sqrt t<2\) 及 \(\eta(0)=0\) 代入引理 (4.1)–(4.3) 即得上述宽松的误差。

取 \(T=250\)。由 [Platt 的有限验证](https://arxiv.org/abs/1305.3087) 和 [BMOR 命题 2.7](https://arxiv.org/pdf/1802.00085)，每个导子对应的低零点 \(|\gamma|\le T\) 均有 \(\beta=1/2\)。不用完整 GRH。按重数计的双向零点数 \(N(t)\) 由 BMOR 命题 2.5 满足
\[
 |N(t)-(t/\pi)\log(bt/(2\pi e))|\le0.399\log(bt)+5.338\qquad(t\ge1).
\]
在 \(1/a\le t\le1/h\) 上有 \(N(t)\le5t+13\)，因为 \(400000/(16h)<e^{15}\)。在 \(1/h\le t\le T\) 上有 \(N(t)\le6t+13\)。

对上述递减 Mellin 上界作分部求和。为包括上端点，把计数函数在 \(T\) 后延长为常数 \(N(T)\)，仍受 \(6t+13\) 控制。上界函数在 \(t\le1/a\) 为常数，导数的负值在接下来的两段分别为 \(2.03/t^2\)、\(2.03(m+1)h^{-m}/t^{m+2}\)。因此
\[
 \sum_{|\gamma|\le T}|G(\rho)|\le
 2.03\left(5\log(a/h)+6(m+1)/m+13a\right)<40.
\]
这也覆盖可能的零纵坐标。

高零点只用 \(\beta\le1\)。按[主弧文档第一节](major105.md)对零点计数主项求导、对余项作分部积分，因 \(bT\le10^8\)，有
\[
 \sum_{|\gamma|>T}|G(\rho)|\le
 \frac{2.03}{(hT)^m}
 \left(\frac{17}{3m}+\frac1{3m^2}+\frac{26+1/(m+1)}T\right)
 <2.21\cdot10^{-9}.
\]
去掉素数幂的总代价小于 \(2\cdot10^9\)，由 \(\theta(y)\le y\log4\) 对 \(y=H^{1/k}\) 求和即得。支集内素数均大于 \(d\)，原特征与诱导本原特征在其上相等。对 \(\varphi(d)\) 个特征作正交投影，只有一个主项，得到
\[
 |Z(d,r)-B/\varphi(d)|
 \le40\sqrt X+2.21\cdot10^{-9}X+2\cdot10^9+10^5.
\]
用 \(\sqrt X<843\cdot10^6,\ B>0.176H\) 即得 (1)。

## 3. 大模数的区间上界

\(\eta(x/X)\) 是区间 \((Xe^{v-a},Xe^{v+a}]\) 的指示函数对卷积变量 \(v\) 的平均，\(|v|\le mh\)。端点取舍在平均下没有影响。每个区间长度 \(y\ge2aXe^{-mh}>0.14H\)，其平均长度为 \(B\)。由 [Montgomery–Vaughan 的 Brun–Titchmarsh 不等式](https://link.springer.com/article/10.1007/s00208-026-03383-y)（Classical Theorem 1），区间内每个简约类的素数至多 \(2y/(\varphi(d)\log(y/d))\)。乘 \(\log x<42\) 再平均，得
\[
 \frac{\varphi(d)Z(d,r)}B
 \le\begin{cases}
 3.75 & d\le2^{24},\\
 5 & d\le2^{32}.
 \end{cases}
\]
这两行都满足 \(y>d\)。代码用指数级数检验分母。

## 4. 单边逐点筛

沿用[素数加四因子证明](prime-plus-four.md)的相对误差递推。这次权重为 \(v(x)=\eta(x/X)\log x\)，网格参数 \(K=64,\ j(d)=\lceil K\log_2d\rceil\)，最高格 \(32K\)。初始小模数误差用 (1)，其中每格模数上端点向上取整。其余格的初始下误差为 1，上误差为 2.75 或 4。按升序逐个筛去 \(3\le p\le29\) 的 \(p\mid q\) 条件。若 \(p\mid n\) 则该类为空，使用同一个两侧上界仍有效。令
\[
 V=\prod_{3\le p\le29,\ p\nmid n}\frac{p-2}{p-1},\qquad
 V_0=\prod_{3\le p\le29}\frac{p-2}{p-1}>0.210113525.
\]
筛后总权重至少 \(BV(1-\ell_0)\)，\(\ell_0<0.001226310\)。再排除 \(q\) 有平方因子的项，余集为 \(T_n\)。对 \(29<p\le2^{16}\) 用模 \(p^2\) 的同余上界。对 \(p>2^{16}\) 用 \(I\) 中的奇数位至多 \(H/(4p^2)+1\) 个满足 \(p^2\mid q\)，且 \(\sqrt q<2\cdot10^9\)。因此平方损失除以 \(BV\) 至多
\[
 s=\sum_{29<p\le2^{16}}\frac{1+u_{j(p^2)}}{p(p-1)}+
 \frac{42(H/(4\cdot2^{16})+2\cdot10^9)}{0.176H V_0}<0.020189595.
\]

取 \(Y=2^{41/2}\)，由 \((7H/2)^8<2^{493}\) 得 \(\tau=4-493/164=163/164\)。权重
\[
 w(q)=1-\frac1{\tau}\sum_{p\mid q}^{\rm mult}(1-\log p/\log Y)_+
\]
在 \(\Omega(q)\ge4\) 时非正，在所有点至多 1。由于 \(T_n\) 中的 \(q\) 无平方因子，总扣款除以 \(BV\) 至多
\[
 a_1=\frac1{\tau}\sum_{29<p\le Y}
 \frac{1+u_{j(p)}}{p-1}\left(1-\frac{\log p}{\log Y}\right)
 <0.951915708.
\]
于是
\[
 \sum_{x\in G_{1,3}(n)} v(x)\ge\sum_{x\in T_n} v(x)w(q)
 \ge 0.176H V_0(1-\ell_0-s-a_1)>42\cdot23480868456243.
\]
程序得到余量 \(1-\ell_0-s-a_1>0.026668388\)。用 \(v(x)\le42\) 并取整即得计数下界。用 \(\log x\ge v(x)\)、\(\log q>42\) 得加权质量的下界。

## 5. 核查与剩余问题

运行 scripts/compute/prime_plus_three.py。指数上下界来自正项 Taylor 级数和几何余项，\(\log_2p\) 用 \(p^{256}\) 的位数向下估计，网格误差均向上舍入。计数取整使用未截断有理数。Lean 的 three_factor_floor 以该筛权总和下界为条件，公理报告只有标准三公理。

计数对象仍含素数加半素数、素数加三个素数的乘积。该计数下界比[原命题所需的逐点必要数量](major105.md)还低。两个困难都存在，不能只靠删除剩下的合数项完成原题。

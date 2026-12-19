# 每 1 982 001 个连续目标偶数中至少 981 个满足原符号不等式

设 \(H,L,C,I,J\) 如[研究台题面](https://www.goldbach.tech/?lemma=L-goldbach-finite-circle-mixed-prime-signed-complement)，并记 \(R(n)\) 为真实双素数的全圆质量，\(M(n)\) 为真实的 105 阶主弧系数。由[精确恒等式](../../lean/scratch/mixed-circle/MixedOrthogonality.lean)，原题在 \(n\) 成立当且仅当 \(R(n)-M(n)+H/4>0\)。

**局部定理**　取任意偶数 \(N\) 满足 \(L+1982000\le N\le C-1982000\)，则

\[
 \#\{u\in2\mathbb Z:\ |u|\le1982000,\ R(N+u)-M(N+u)+H/4>0\}\ \ge981.       \tag{1}
\]

因此任意连续 1 982 001 个目标偶数中至少有 981 个达标。至多能有 1 981 020 个连续失败的目标偶数。结论没有指定达标点为 \(N\)。所有配对都在题面原窗口内，且两边都为真素数。

以下是纸面证明。[有理数脚本](../../scripts/compute/short_signed.py)复核常数，[ShortSigned.lean](../../lean/scratch/mixed-circle/ShortSigned.lean)核验最后的加权计数传递和取样常数。解析估计及其输入仍未全部形式化。[BibTeX](../../papers/short-signed.bib) 记录所用文献。未假设完整 RH。本次不用 [Helfgott 小弧主定理](https://arxiv.org/pdf/1205.5252)，其 \(x\ge 2.16\cdot10^{20}\) 和特定平滑权条件不匹配这里的 \(H\) 和矩形窗。

## 1. 正部支集窄且频域衰减快的核

定义
\[
 r=9/5,\quad S=80,\quad \tau=1100000,\quad d=\tau/H,\quad a=1155,\quad U=1982000,
\]
\[
 g(v)=\int_0^{\pi/2}\cos(t)\cos(vt)\,dt=\frac{\cos(\pi v/2)}{1-v^2},
 \qquad f(v)=(1-v^2/r^2)g(v)^2 e^{-v^2/(2S^2)} .
\]
商在 \(\pm1\) 处取极限 \(\pi/4\)。记 \(f_+=\max(0,f)\)。由积分表示，\(g\) 在 \(0\le v\le2\) 非负递减，因而 \(f_+\) 在 \(v\ge0\) 递减。用偶平移的非负权
\[
 W(u)=\frac2\tau f_+\left(\frac{(|u|-a)_+}{\tau+1}\right)
 \quad (u\in 2\mathbb Z),\qquad w=\sum_u W(u).
\]
其最大值为 \(2/\tau\)，当 \(|u|\ge U\) 时为 0，因为 \(a+r(\tau+1)=1981156.8<U\)。由单调性
\[
 w\le \frac{2(a+1)}\tau+\frac{\tau+1}\tau\int_{\mathbb R} f_+(v)\,dv<1.846.       \tag{2}
\]
脚本在正半轴用 1800 个长 \(1/1000\) 的小区间取左端上界，并略去高斯，得积分小于 1.841311。

采用角频率变换 \(\widehat h(s)=\int_{\mathbb R}h(v)e^{isv}\,dv\)。有
\(\widehat g(s)=\pi\cos s\) 于 \(|s|\le\pi/2\)，支集外为零。由卷积求 \(\widehat{g^2}\)，再加其二阶导数的 \(r^{-2}\) 倍，得核中略去高斯的部分的变换
\[
 K(s)=\frac{\pi}4\big(A(\pi-|s|)\cos s+B\sin |s|\big)\mathbf1_{|s|\le\pi},
 \quad A=1-r^{-2},\quad B=1+r^{-2}.
\]
求二阶导数之前 \(\widehat{g^2}\) 及其一阶导数在拼接处连续，所以没有点质量。记 \(K_S=\widehat f\)，它是 \(K\) 与标准差 \(1/S\) 的正态概率密度的卷积。全实轴有 \(|K|\le3,\ |K'|\le4\)（导数取几乎处处意义），在开区间 \((0,\pi)\) 有 \(|K''|\le5\)。这里 \(|K|\le3\) 也可由 \(\pi(A\pi+B)/4<3\) 得出。因 \(K'(s)\ge-(\pi^2 A/4)s\) 于 \(0<s<\pi\)，有
\[
 K_S(0)\ge \pi^2 A/4-S^{-2}>1.705.
\]

对卷积使用 Jensen 不等式及对称性，得
\[
 \int_0^\infty K_S(s)^2ds\le\int_0^\pi K(s)^2ds<4.49,\qquad
 \int_0^\infty s^2K'_S(s)^2ds\le\int_0^\pi(s^2+S^{-2})K'(s)^2ds<4.49.          \tag{3}
\]
脚本取 2048 个中点，用 \(|K'|,|K''|\) 控制区间变动，\(\pi\) 以 \(3.14159<\pi<3.14160\) 包围，固定 \(s\) 时两个公式对 \(\pi\) 参数的偏导均小于 3。正弦、余弦的截断误差由 \(\pi^{22}/22!<10^{-10}\) 控制。两项上界向上舍入到百万分位为 4.310770 和 4.271785。

## 2. 显式公式与高零点

对 \(y\in[H/2,H]\) 令 \(\delta=\tau/y\in[d,2d]\)，
\[
 P(y)=\frac1{\tau}\sum_{l\ge1}\Lambda(l) f\left(\frac{\log(l/y)}{\delta}\right),
 \quad \Phi(z)=\int_{\mathbb R} f(v)e^{zv}\,dv .
\]
取 \(T=3\cdot10^{12}\)。下面证明
\[
 P(y)\ge1.703-|F(y)|,\qquad
 F(y)=y^{-1/2}\sum_{|\gamma|\le T}e^{i\gamma\log y}K_S(\delta\gamma).       \tag{4}
\]
这里零点 \(\rho=\beta+i\gamma\) 按重数计。由 [Platt、Trudgian](https://arxiv.org/abs/2004.09765) 的验证，\(|\gamma|\le T\) 时 \(\beta=1/2\)。临界带内没有实零点，这也由交错 zeta 级数在 \(0<s<1\) 为正可知。

在 [Helfgott 引理 4.1](https://arxiv.org/pdf/1305.2897) 取导子 1，附加相位 0，尺度 \(y\)，平滑函数 \(\eta(t)=f(\log t/\delta)\)，\(\eta(0)=0\)。对数高斯保证它与导数满足引理中的可积性条件，Mellin 变换为 \(\delta\Phi(\delta s)\)，故
\[
 P(y)=\Phi(\delta)-\sum_\rho y^{\rho-1}\Phi(\delta\rho)+E_y,\qquad
 |E_y|\le 6.01\|\eta'\|_2/(\tau\sqrt y)<0.0008.
\]
为核对范数，用 \(|g|\le1, |g'|\le1\)，在 \(|v|\ge2\) 另有 \(|g|\le 2/v^2\)。乘积法则给出 \(|f'(v)|\le20e^{-v^2/(2S^2)}\)，故
\(\|\eta'\|_2^2=\delta^{-1}\int |f'(v)|^2e^{-\delta v}dv\le20^2\cdot400/d<10^{22}\)。
同理
\(\int |v f(v)| e^{2d|v|}\,dv<1000\)，在 \(|v|\le2\) 直接估计，在外部用 \(|v(1-v^2/r^2)g^2|\le4/|v|\) 及高斯。故当 \(|\xi|\le 2d\)，
\[
 |\Phi(\xi+is)-K_S(s)|\le1000|\xi|.
\]

记 \(N_\zeta(t)\) 为正纵坐标至 \(t\) 的零点数，
\(L_0(t)=t\log(t/(2\pi e))/(2\pi)\)，\(L_0(0)=0\)。
[Bellotti、Wong 定理 1.1](https://arxiv.org/pdf/2412.15470v2) 第二式给出
\[
 |N_\zeta(t)-L_0(t)|\le0.112\log t+0.12567\log\log t+3.77417\quad(t\ge e).
\]
至 \(T\) 右侧小于 8，在 \(0\le t<e\) 用 \(N_\zeta(e)<4,\ |L_0|\le1\) 也成立。又 \(L_0'(t)\le4.3\) 至 \(T\)，所以低零点总数至多 \(2(8+4.3T)\)。因此把低零点和中的 \(\Phi\) 换成 \(K_S\) 代价小于 \(10^{-4}\)，主项 \(\Phi(\delta)>1.705-2d\cdot1000\)。

对 \(|\gamma|>T\) 只用 \(\beta\le1\)。高斯与紧支集 \(K\) 卷积的公式对复参数仍成立，故
\[
 |\Phi(\delta\rho)|\le 3 e^{S^2(2d)^2/2}
 \exp\!\left(-S^2(d|\gamma|-\pi)^2/2\right)
 \le4\exp(-78-(|\gamma|-T)/10^9).
\]
这里积分移到高斯尾部后用了标准正态的单侧指数界。对 \(t\ge T\)，上述零点计数公式及 \(\log(t/T)\le(t-T)/T\) 给出 \(N_\zeta(t)\le16+5t+t^2/T\)。对尾部按此多项式分部求和，两种符号总贡献小于 \(10^{-12}\)。合并即得 (4)。

## 3. 可变频率系数的均方

令 \(\Gamma\) 为 \([-T,T]\) 内零点纵坐标的多重集。由上一节的计数界，对任意区间 \(J_0\) 有
\[
 \#(\Gamma\cap J_0)\le16+4.3|J_0|.
\]
同一半轴上用两端差，跨零时在两边分别从 0 起数，闭端点用单侧极限。对任意复系数 \(c_\gamma\) 得
\[
 \int_{H/2}^H\left|\sum_{\Gamma}c_\gamma e^{i\gamma\log y}\right|^2\frac{dy}y
 \le63\sum_\Gamma |c_\gamma|^2.                                       \tag{5}
\]
证明时把对数区间平移至以 0 为中心，其半长小于 0.347。取 \(b=2.3\)，在这个区间 \(\sin(bv)/(bv)\ge 1-(0.347b)^2/6=:c\)。用 \(c^{-2}(\sin(bv)/(bv))^2\) 在全实轴上控制指示函数。变换为 \(\pi/(bc^2)(1-|s|/(2b))_+\)。每一行的三角权之和至多
\(\int_0^1(16+4.3\cdot4bt)\,dt=16+8.6b\)。用 \(2|zw|\le|z|^2+|w|^2\)，总常数小于 63。

对 \(G(s)=K_S(s)^2\) 及 \(G(s)=s^2K'_S(s)^2\)，任意 \(\lambda\in[d,2d]\) 均有
\[
 \sum_{\Gamma} G(\lambda\gamma)\le8.61\cdot4.5/\lambda .             \tag{6}
\]
对正纵坐标作 Stieltjes 分部求和。主项由 (3) 至多 \(4.3\cdot4.49/\lambda\)。误差至多 \(8(\sup G+\int_0^{\lambda T}|G'|)\)。因 \(\lambda T<7,\ |K_S|\le3,\ |K'_S|\le4,\ |K''_S|\le4S\)，括号内至多 \(1000+2\cdot10^6\)。二阶导数界由高斯密度导数的 \(L^1\) 范数小于 \(S\) 得出。两种符号相加得 (6)。

特别注意 (4) 中 \(\delta\) 随 \(y\) 而变。把每个系数写成
\[
 K_S(2d\gamma)-\int_d^{2d}\mathbf1_{\lambda\ge\tau/y}\,
          (\lambda\gamma) K'_S(\lambda\gamma)\frac{d\lambda}{\lambda}.
\]
指示函数对所有 \(\gamma\) 相同。由 Minkowski 积分不等式、(5)、(6)，并把 \(y^{-1/2}\) 吸收进测度，得到
\[
 \left(\int_{H/2}^H |F(y)|^2dy\right)^{1/2}
 \le\sqrt{63\cdot8.61\cdot4.5/d}\left(\frac1{\sqrt2}+2-\sqrt2\right)
 <61000000 .                                                       \tag{7}
\]

## 4. 在互补素数上的取样

取全部素数 \(q\) 满足 \(H/2+3000000\le N-q\le H-3000000\)。都属于 \(J\)。由 [Büthe 定理 2](https://arxiv.org/pdf/1511.02032)，\(1423\le t\le10^{19}\) 时 \(t-1.95\sqrt t\le\theta(t)<t\)。故
\[
 0.49999H<\sum_q\log q<0.50001H.
\]
对每个这样的 \(q\)，令 \(y=N-q+v\)，对 \(-a<v\le a\) 均匀取平均，记作 \(\mathbb E_v\)。固定实数 \(y\) 时，相应的 \(q\) 在长度为 \(2a=2310\) 的半开区间中，至多有 \(\varphi(2310)=480\) 个，因为它们都与 2310 互素。于是 Cauchy 不等式和 (7) 给出
\[
 \left(\sum_q\log q\,\mathbb E_v |F(N-q+v)|\right)^2
 \le0.50001H\cdot\frac{43\cdot480}{2310}\,61000000^2 <(0.129H)^2 .      \tag{8}
\]
此步没有把素数上的点值和连续均方混同。

若 \(f(\log(l/y)/\delta)>0\)，写 \(z=\log(l/y)/\delta\)，则
\[
 |l-y|\le \tau e^{2dr}|z|\le(\tau+1)|z|,\qquad |l+q-N|<U .
\]
因此 \(l\in I\)，而当 \(l\) 为素数时，\(u=l+q-N\) 是偶数，\(W(u)\ge2f(z)/\tau\)。可以丢掉负权项来取得上界。对真素数幂 \(l=p^k,k\ge2\)，只需控制正贡献。其 \(\Lambda\) 总质量至多 \(2\cdot10^9\)，因为 \(\theta(t)\le t\log4\) 且
\(1.4(\sqrt H+62H^{1/3})<2\cdot10^9\)。每个 \(l\) 对应至多 \(2U+1\) 个 \(q\)，且 \(f_+\le1\)。乘 \(2/\tau\) 后总损失小于 \(10^{-6}H\)。由 (4) 和 (8) 得
\[
 \sum_u W(u)R(N+u)
 \ge2\sum_q\log q\ \mathbb E_v P(N-q+v)-10^{-6}H
 >1.4449H .                                                       \tag{9}
\]

## 5. 直接平均真素数主弧

由 Büthe 的界和 Parseval，
\[
 \int_0^1 |S_I(t)S_J(t)|dt
 \le H\sqrt{0.50001\cdot41.45\cdot0.75301\cdot42.71}<26H .
\]
写 \(B(t)=\sum_u W(u)e^{-2\pi iut}\)。在分母 \(3\le s\le105\) 的弧上，\(\|2t\|_{\mathbb R/\mathbb Z}>1/106\)，因既约分数的分子乘 2 不被 \(s\) 整除。单峰性和差分求和给出
\(|B(t)|\le(2/\tau)/\sin(\pi/106)\)。
在分母 1 与 2 的两条弧上用 \(|B(t)-w|\le2\pi U(105/H)w\)。两条弧与其余弧不交，模 1 合并两条半弧。由于素数和 \(N\) 的奇偶性，平移半圈不改变乘积与相位的组合。

对这两条弧，记 \(\beta\) 为相对中心偏移，\(z=H\beta\)。用连续指数积分 \(V_D(\beta)=\int_D e^{2\pi i t\beta}\,dt\) 近似两窗素数和。这里 \(D\) 取 \((H/2,H]\) 或 \((L-H,7H/2]\)，第二窗两端的变更只涉及偶合数。由 Büthe 的界分部积分，各窗误差至多 \(E_D(2+2\pi|z|)\)，两窗 \(E_D\) 分别取 \(2\cdot10^9,4\cdot10^9\)。利用 \(|V_D|\le H\min(1,1/(\pi |z|))\)，两窗乘积误差至多 \(2.41\cdot10^{-8}H^2\)，总弧长 \(315/H\)，积分误差小于 \(8\cdot10^{-6}H\)。

由 Fourier 反演，全轴连续系数为两窗反射交集长度，至多 \(H/2\)。截断在 \(|\beta|\le b/H\) 的绝对尾部至多 \(2H/(\pi^2 b)\)。分别取 \(b=105,52.5\)，两条弧合计至多 \((1+6/(105\pi^2))H\)。乘 \(w\) 时连续近似误差也要乘 \(w\)。因此
\[
 \sum_u W(u)M(N+u)
 \le w(1+6/(105\pi^2)+8\cdot10^{-6})H
 +26H\left(\frac{2}{\tau\sin(\pi/106)}+2\pi U(105/H)w\right)
 < (1.0058w+0.0017)H .                                           \tag{10}
\]

## 6. 计数

由 (2)、(9)、(10)，加权总余量大于
\((1.4449-0.7558\cdot1.846-0.0017)H>0.047H\)。
每个非正余量点的加权贡献至多 0。每个正余量点由 Parseval 和补弧恒等式贡献至多 \((2/\tau)26.25H\)。故正余量点数大于 \(0.047\tau/(2\cdot26.25)>980\)，证明 (1)。

在同一证明中，至少有一处的 \(R(n)/H>1.4449/1.846>0.7827\)。由对数权重上界 \(1763.35\)，该处有超过 \(4.43\cdot10^{14}\) 个真素数对。这里不要求这处与达标点相同。

## 复算与边界

在项目根目录用指定 Python 运行 scripts/compute/short_signed.py。先在 Lean 4.36.0 中编译 MixedOrthogonality.lean 和 SignedDensity.lean，再检查 ShortSigned.lean。后者的 weighted_successes、short_signed_count、sample_cap 均只依赖标准三公理。short_signed_count 的前提含 (9)、(10) 等输入。本文没有将这些前提声明为已在 Lean 中核验。

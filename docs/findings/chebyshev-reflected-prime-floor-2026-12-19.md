# 两个素数窗口的显式下界与逐点反射

[ChebyshevThirty.lean](../../lean/scratch/mixed-circle/ChebyshevThirty.lean)
和 [ReflectedPrimeFloor.lean](../../lean/scratch/mixed-circle/ReflectedPrimeFloor.lean)
在 Lean 4.36.0 下核验了以下无条件计数。所有对数均为自然对数。

| 集合 | 素数个数下界 |
|---|---:|
| 第一窗 \(I=(H/2,H]\) | 9 237 000 000 000 000 |
| 第二窗 \(J=[L-H,C-H/2-1]\) | 6 100 000 000 000 000 |
| 每个 \(L\le n\le C\) 的反射窗 \([n-H,n-H/2-1]\) | 200 000 000 000 000 |

第一项改进了旧的中心二项式估计。第三项计数与 \(I\) 配对的全部素数补数，
尚未要求对应的第一项也是素数。

## 带有显式常数的切比雪夫估计

记 \(f(t)=\log(\lfloor t\rfloor!)\)，令

\[
F(x)=f(x)-f(x/2)-f(x/3)-f(x/5)+f(x/30).
\]

由 \(\sum_{d\mid m}\Lambda(d)=\log m\) 和有限交换求和，

\[
F(x)=\sum_{d\le x}\Lambda(d)\,w(\lfloor x/d\rfloor),
\quad
w(k)=k-\lfloor k/2\rfloor-\lfloor k/3\rfloor-\lfloor k/5\rfloor+\lfloor k/30\rfloor.
\]

核验 30 个余数可得 \(w\in\{0,1\}\)，且在 1 至 5、7 至 9 上都等于 1。
因此

\[
\psi(x)-\psi(x/6)+\psi(x/7)-\psi(x/10)\le F(x)\le\psi(x).
\]

利用 Mathlib 中 Real.sum_log_le 与 Real.le_sum_log，得到对整数 \(x\ge30\)

\[
|F(x)-A x|\le5(\log x+1),\quad
A=\tfrac{\log 2}2+\tfrac{\log3}3+\tfrac{\log5}5-\tfrac{\log30}{30},
\quad 0.92129\le A\le0.92130.
\]

对 \(x\le C\)，误差上界至多 220。把上界用于 \(F(x)\)，下界用于
\(\psi(x/7)\)，并在 \(x/6,x/10\) 递归，强归纳给出

\[
0.92129x-220\le\psi(x)\le1.07685x+1000\sqrt x
\qquad(30\le x\le C,\ x\in\mathbb N).
\]

上界系数满足
\(1.07685(1-1/6-1/10)>0.92130-0.92129/7\)。
小于 210 的归纳基础用 Mathlib 的 Chebyshev.psi_le。
再用 \(0\le\psi(x)-\theta(x)\le2\sqrt x\log x\)，即可推出表格第一、二行。
此外，Lean 还验证 \(\theta(H)-\theta(H/2)\ge382863900000000000\)。

## 跨过最短反射窗的 7/6 比例

前述估计直接相减在 \(n=C\) 处不足。令整数 \(N=6(n-H/2-1)\)，则
\((N/7,N/6]\) 内的每个整数都属于反射窗。对 \(k=\lfloor N/d\rfloor\)，记

\[
b(k)=\lfloor k/70\rfloor-\lfloor k/72\rfloor-\lfloor k/2520\rfloor.
\]

由 \(1/70=1/72+1/2520\) 可知 \(b(k)\ge0\)。
Lean 内核逐一判定 \(0\le k<84\) 的不等式，并用 \(0\le w\le1\)
覆盖 \(k\ge84\)，得到

\[
w(\lfloor k/6\rfloor)-w(\lfloor k/7\rfloor)
\le 1_{[6,7)}(k)+1_{[42,49)}(k)+b(k)+1_{[84,\infty)}(k).
\]

其中 \(b\) 用于覆盖 \(k=70,71\)。乘以 \(\Lambda(d)\) 求和可得

\[
F(N/6)-F(N/7)\le\psi(N/6)-\psi(N/7)+\psi(N/42)-\psi(N/49)+B(N)+\psi(N/84),
\]
\[
B(N)=f(N/70)-f(N/72)-f(N/2520)\le0.00183N+138.
\]

最后一个界使用 \(\log(72/70)\le1/35\) 和 \(\log36\le3.6\)。
当除法有余数时，三个阶乘的参数各自取整，证明保留了独立取整的误差。

代入上述切比雪夫估计，主项余量的系数至少为

\[
\frac{0.92129}{6}-\frac{0.92130}{7}-\frac{1.07685}{42}
+\frac{0.92129}{49}-0.00183-\frac{1.07685}{84}>0.0004469.
\]

对 \(19.4\cdot10^{18}\le N\le6C\)，扣除全部误差后有
\(\theta(N/6)-\theta(N/7)\ge8.6\cdot10^{15}\)。
每个素数权重至多 43，因此反射窗至少含 \(2\cdot10^{14}\) 个素数。
本结论对目标范围内的每个整数成立，无须假定偶性。

## 双素数问题还需要交集

令 \(P=I\cap\mathbb P\)，\(Q_n=\{p\in I:n-p\in\mathbb P\}\)，
\(R(n)=|P\cap Q_n|\)。反射映射保证表格第三行给出 \(|Q_n|\ge2\cdot10^{14}\)。
Lean 还验证了

* \(|P|\le64R(n)\) 足以保证 \(R(n)\ge143920000000000\)。
* \(3|P|\le100R(n)\) 足以保证 \(R(n)\ge277000000000000\)。
* 如果 \(R(n)<143920000000000\)，则
  \(|P\setminus Q_n|\ge9093080000000001\) 且
  \(|Q_n\setminus P|\ge56080000000001\)。

这些增强的单窗下界仍不能保证双素数交集非空，更无法单独推出补弧符号不等式。

## 复核

依次以同一 Lean 4.36.0 工具链编译 MixedOrthogonality.lean、
ChebyshevThirty.lean、ReflectedPrimeFloor.lean。前两者需要在同一目录输出 olean，
并将该目录追加到官方依赖的 LEAN_PATH。两个新增文件的公理报告均只列出
propext、Classical.choice 和 Quot.sound。所有估计直接由 Mathlib 引理推出，
没有将素数表或数值拟合当作数学前提。

# Chebyshev ψ 的自适应分段筛

分段筛按 $b=\min(B,a+\lfloor a/200000\rfloor)$ 生成网格，其中 $a$ 是当前左端点，$B$ 是计算上限。程序用已有的 Möbius 分组和定点阶乘对数计算起点上界，随后累加各段的素数权重和高次素数幂。每个素数以右端点的 $\log b$ 向上放宽。筛只保存与 30 互素的剩余类，另预先筛去小素数 7、11、13、17。独立 odd sieve 在 18 个区间的复核中给出了相同计数。

设 $D=2^{50}$，$U_b$ 是 $D\psi(b)$ 的整数上界。对每个闭区间 $[a,b]$，程序核验

$$
10^9 (U_b-Da)\le D\bigl(6836a-1120000000(\lfloor\sqrt a\rfloor+1)\bigr).
$$

由 $\psi$ 的单调性，$\psi(x)-x\le\psi(b)-a$。左端点处的 $\lfloor\sqrt a\rfloor+1$ 向上放宽了 $\sqrt a$，目标右端 $6.836\cdot10^{-6}x-1.12\sqrt x$ 在 $x\ge 10^{12}$ 单调递增，故每个通过的端点检验覆盖整个闭区间。

| 已通过外部整数计算的区间 | 网格块 | 素数 | 高次素数幂 | 最小余量的向下取整值 | 耗时 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $[10^{12},1.01\cdot10^{12}]$ | 1,991 | 361,840,208 | 370 | 565,011 | 27.44 秒 |
| $[10^{12},1.02\cdot10^{12}]$ | 3,961 | 723,550,335 | 753 | 565,011 | 15.04 秒 |
| $[10^{12},1.1\cdot10^{12}]$ | 19,063 | 3,612,791,400 | 3,588 | 565,011 | 35.72 秒 |
| $[10^{12},2\cdot10^{12}]$ | 138,630 | 35,693,984,121 | 29,927 | 373,822 | 304.92 秒 |
| $[9.9\cdot10^{12},10^{13}]$ | 2,011 | 3,341,312,290 | 1,066 | 14,139,483 | 181.75 秒 |

五次试验依表格顺序分别使用 2、6、6、8、4 个筛线程。部分试验与其他核验任务同时运行。左端扩展至 $2\cdot10^{12}$ 后，最小余量所在块的左端点为 `1168475136149`。起点的 $D(\psi(10^{12})-10^{12})$ 上界为 `59614512641655256327`，首段的总素数和高次素数幂计数也与[旧筛计算](./psi-left-interval-sieve-2026-12-03.md)一致。

## 复算

```powershell
g++ -std=c++17 -O3 -march=native -Wall -Wextra -static -pthread scripts/compute/mertens_adaptive_sweep.cpp -o mertens_adaptive_sweep.exe
.\mertens_adaptive_sweep.exe --self-test
.\mertens_adaptive_sweep.exe 1000000000000 1100000000000 6
```

加 `--csv` 输出左端点、右端点、素数个数和 $U_b$。任意以整数为端点的子区间都可单独复算，每次从该子区间的左端点重算 Möbius 起点。

区间推导 `MertensAdaptiveGrid.of_scaled_grid` 已通过 Lean 4.36.0 核验。`#print axioms` 只列出 `propext`、`Classical.choice` 和 `Quot.sound`。[Lean 引理](../../lean/proofs/mertens-upper/MertensAdaptiveGrid.lean)

C++ 筛计数和当前 Möbius 起点数值仍是外部整数计算。

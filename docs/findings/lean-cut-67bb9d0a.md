# 拆题证明记录：`L-goldbach-cut-67bb9d0a3905be08e07a997a`

## 结论

**定理已在本地用研究台锁定的工具链（Lean 4.36.0 + 固定版本 Mathlib）编译通过**，证明只依赖三条标准公理，
文件通过研究台的静态守卫。核验器 `checklemma` 的拆题模式（`reduce`）的运行结果记在
`lean/proofs/cut-67bb9d0a/verification.md`。**尚未提交到协作仓库。** 而且这个任务在夜里已被研究台关闭（见下一节），目前无法提交。

## 任务已关闭

07:30 查询研究台：本任务 `claims_closed`。原因是父题 `L-goldbach-rh-schoenfeld-pi-assembly` 已被直接证明
（约 02:14），它下面的三套拆题都标为「被取代」，子前提随之停止领取。
选题时（02:52）用的是 01:50 的任务快照，没有重新核对当前状态。可提交的是另一个衔接型拆题，见 `status-2026-11-29.md`。

## 文件

| 文件 | 内容 |
|---|---|
| `lean/proofs/cut-67bb9d0a/Cut67bb9d0a.lean` | 证明（124 行）。提交时定理名要改成研究台分配的模块名 |
| `lean/proofs/cut-67bb9d0a/parent_statement.txt` | 父题的冻结命题，与任务快照逐字节一致 |
| `lean/proofs/cut-67bb9d0a/compile_and_axioms.log` | `lake env lean` 的输出与 `#print axioms` |
| `lean/proofs/cut-67bb9d0a/verification.md` | 各项核验的记录 |
| `lean/scratch/prover-b/` | 做出这个证明的工作目录，`NOTES.md` 是数值账本和死路记录 |
| `lean/scratch/prover-a/` | 主 agent 的另一条尝试（未完成，见下） |

## 命题与前提

父题：对 30000 ≤ x ≤ 10¹⁰，|θ(x) − x| ≤ 3.9252·√x。

- 前提 T₁（研究台已有任务 `L-goldbach-cut-0591a6f08ab0a403450af054`，原文复用）：
  对 10⁶ ≤ x ≤ 10¹⁰，|ψ(x) − x| ≤ 0.94·√x。
- 前提 T₂（新子题）：对 30000 ≤ x ≤ 10⁶，|θ(x) − x| ≤ 3.9252·√x。

## 证明的数学内容

x ≤ 10⁶ 时就是 T₂。以下设 x ∈ [10⁶, 10¹⁰]。

1. **三角不等式。** θ(x) ≤ ψ(x)，所以 ψ(x) − θ(x) ≥ 0，于是

   |θ(x) − x| ≤ |ψ(x) − x| + (ψ(x) − θ(x)) ≤ 0.94·√x + (ψ(x) − θ(x))。

2. **素数幂修正的分解**（Mathlib：`Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`）：

   ψ(x) − θ(x) ≤ ψ(√x) + ψ(x^{1/3}) + ψ(x^{1/5})。

3. **每一项的界**（Mathlib：`Chebyshev.psi_le`，t ≥ 1 时 ψ(t) ≤ log 4·t + 2·√t·log t），
   并用 log 4 ≤ 1.387、log x ≤ 23.1：

   - ψ(√x) ≤ 1.387·√x + 23.1·x^{1/4}；
   - ψ(x^{1/3}) ≤ 1.387·x^{1/3} + 15.4·x^{1/6}；
   - ψ(x^{1/5}) ≤ 1.387·x^{1/5} + 9.24·x^{1/10}。

4. **各次根相对 √x 的衰减**（x ≥ 10⁶）：x^{1/3} ≤ 0.1√x，x^{1/4}、x^{1/5} ≤ 0.04√x，x^{1/6}、x^{1/10} ≤ 0.01√x。
   合计 ψ(x) − θ(x) ≤ (1.387·0.14 + 23.1·0.04 + 15.4·0.01 + 9.24·0.01)·√x ≈ 1.365·√x；证明里放宽到 2.76·√x。

5. **合并。** |θ(x) − x| ≤ (0.94 + 2.76)·√x = 3.70·√x ≤ 3.9252·√x。

## 为两条前提提供的证据

- T₂（短区间的直接验证）：数值上成立。`[30000, 10⁶]` 的 970001 个整数逐一检查，无违反；
  整个 `[30000, 10⁸]` 上 max |θ(x) − x|/√x = 1.833（x → 302831⁻）。见 `theta-num-profile.md`。
- T₁：Büthe（arXiv:1511.02032，定理 2）证明了 |x − ψ(x)| ≤ 0.94√x 对 11 < x ≤ 10¹⁹ 成立。见 `lit-explicit-chebyshev-mertens.md`。

## Lean 上的教训（走不通的路）

1. **Mathlib 的常数与想当然的不同。** 我起初以为 `Chebyshev.psi_le_const_mul_self` 给的是 log 4·x，
   实际是 (log 4 + 4)·x ≈ 5.39·x，按它算 0.94 + 5.39·1.116 > 3.9252，归约不成立；
   `psi_sub_theta_le_psi_add_psi_add_psi` 也只有三项（2、3、5），不是四项。
   子 agent `prover-b` 和 `theta-num` 各自独立发现了这一点。正确的工具是主项为 log 4·t 的 `Chebyshev.psi_le`。
2. **指数写成 `(1 : ℝ) / n` 会让编译时间爆炸。** `x ^ ((1 : ℝ) / n)` 这种写法在 `gcongr`、`calc` 里
   反复触发 400 万心跳的超时，每次编译十分钟以上。改成 `(n : ℝ)⁻¹`，Mathlib 引理里的 `1 / n`
   在使用处用 `one_div` 改写，就正常了。
3. **`calc` 第一步的右端不是目标右端时，会做一次昂贵的定义等价检查。**
   第一步右端是两个根式之积、目标是 `√x` 时，Lean 试图直接判定二者定义等价（要展开 `rpow`），同样超时。
   改成显式的 `have` 加 `rw` 即可。
4. **未完成的另一条路线**（`lean/scratch/prover-a/Cut67bb9d0a.lean`，以 `sorry` 结尾，仅作记录）：
   用 `Chebyshev.psi_eq_theta_add_sum_theta'` 把 ψ − θ 写成 Σ_{n=2}^{34} θ(x^{1/n})，
   再用 `theta_le_log4_mul_x` 得到 ψ − θ ≤ log 4·(√x + 3·x^{1/3} + 29·x^{1/6}) ≤ 1.59·log 4·√x。
   这条路在数学上同样可行（0.94 + 2.205 = 3.145）。07:24 修好结尾后在项目里编译，还剩两处错误
   （`hdecomp` 里 `one_div` 的改写没有生效；`mul_le_mul_of_nonneg_left` 的乘数需要显式给出），
   没有再继续。这个文件**不是证明**，卡点记在 `lean/scratch/prover-a/NOTES.md`。
5. **编译时间因方式而异。** 用 `lake env lean` 单独编译文件约 8 分钟；在项目里用 `lake build` 编译同一文件
   只要 33–48 秒（项目的 `lakefile.toml` 设了自己的 Lean 选项）。研究台走的是后者。
   单独编译慢的原因没有查清。
6. **并行尝试有效。** 两条互不通气的尝试里，`prover-b` 先成功；主 agent 随后独立重编译并核对了它的文件。

## 重跑核验

```bash
cd /d/math/Goldbach && bash scripts/setup/verify_cut.sh \n  lean/proofs/cut-67bb9d0a/Cut67bb9d0a.lean lean/proofs/cut-67bb9d0a/parent_statement.txt reduce
```

脚本依次做静态守卫、以临时模块名构建、运行核验器、删除临时文件，约 3 分钟，不领取也不提交。
2026-11-29 07:23 用它对 `lean/proofs/` 里的文件重跑过一次，结果 ACCEPTED。

## 并行尝试的结果

| 尝试 | 结果 |
|---|---|
| `prover-b`（子 agent） | 成功，03:3x 编译通过，公理正确 |
| `prover-a`（主 agent） | 未完成（剩两处编译错误），见上面第 4 条 |

## 附：一个查出来是重复的拆题（不做）

`L-goldbach-cut-873df04f1331378f9cb3b435`（ψ 误差界，[10¹⁰, 10¹⁹]）看似可以拆成
`cut-79e31153…`（[10¹⁰, 10¹⁴]）与 `cut-b5b9f08c…`（[10¹⁴, 10¹⁹]）两段。查任务快照后发现
研究台上这两条子题正是由这样一套拆题产生的，重复拆法只计一次。没有提交。

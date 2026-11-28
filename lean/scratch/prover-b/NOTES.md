# `Cut67bb9d0a` 证明记录（prover-b）

> 任务：`L-goldbach-cut-67bb9d0a3905be08e07a997a` 的拆题——由两条前提推出父题
> （θ 的显式误差界 `|θ(x) − x| ≤ 3.9252 √x`，`30000 ≤ x ≤ 10¹⁰`）。
> 本页记录最终做法、数值账本，以及**试过但走不通的写法**，便于团队不必重走。

## 1. 结果

| 项目 | 结果 |
|---|---|
| 最终文件 | `lean/scratch/prover-b/Cut67bb9d0a.lean` |
| 编译 | `lake env lean` 零错误、零警告（Lean 4.36.0 + Mathlib `fc4f59e`，一次约 45–80 秒） |
| 公理 | `#print axioms Cut67bb9d0a` 输出 `[propext, Classical.choice, Quot.sound]` |
| 行数 | 全文件 124 行；证明脚本第 13–124 行共 112 行，其中非空且非注释 98 行 |
| 静态守卫自查 | 双引号、书名号、百分号、`sorry` 等禁用词全部 0 次；`theorem` 1 次；`import` 仅第 1 行；无 `set_option`、无属性 |
| 冻结文本 | 定理陈述与任务给出的 8 行逐字节一致（`diff` 通过，非 ASCII 码点均为标准符号） |
| 模块内容 | 用 `run_cmd` 枚举过：该文件只产生一个常量 `Cut67bb9d0a`，没有辅助 matcher 或引理 |

复现：

```bash
export ELAN_HOME=/d/math/Goldbach/tools/elan PATH="/d/math/Goldbach/tools/elan/bin:$PATH"
cd /d/math/Goldbach/lean/gp/lean
lake env lean /d/math/Goldbach/lean/scratch/prover-b/Cut67bb9d0a.lean
```

公理核验在单独的临时文件里做（主文件内容 + 一行 `#print axioms Cut67bb9d0a`），可随时重新生成：

```bash
D=/d/math/Goldbach/lean/scratch/prover-b
{ cat $D/Cut67bb9d0a.lean; echo; echo "#print axioms Cut67bb9d0a"; } > $D/Axioms.lean
lake env lean $D/Axioms.lean    # 期望输出：'Cut67bb9d0a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`Axioms.lean` 是临时文件，交付时已删除；上面两条命令可原样重建。）

## 2. 与任务说明不一致的 Mathlib 事实（重要）

任务说明里对两条引理的描述与这个版本的 Mathlib 不符，直接影响证明路线：

| 任务说明 | Mathlib 实际陈述 |
|---|---|
| `psi_sub_theta_le_psi_add_psi_add_psi` 有四项（含 `x ^ (7:ℝ)⁻¹`） | 只有三项：`ψ x − θ x ≤ ψ (x ^ 2⁻¹) + ψ (x ^ 3⁻¹) + ψ (x ^ 5⁻¹)`。另一侧 `psi_sub_theta_ge_psi_add_psi_add_psi` 才是 2、3、7 |
| `psi_le_const_mul_self`：`ψ t ≤ log 4 * t` | 实际是 `ψ x ≤ (log 4 + 4) * x`，常数约 5.386 |

所以**说明里给的账算不通**：用 `(log 4 + 4)` 得 `ψ − θ ≤ 5.386 · 1.1398 √x ≈ 6.13 √x`，
加 0.94 远超 3.9252。真正可用的是 Mathlib 同一文件里更细的两条：

- `Chebyshev.psi_le {x} (hx : 1 ≤ x) : ψ x ≤ log 4 * x + 2 * √x * log x`
- `Chebyshev.theta_le_log4_mul_x {x} (hx : 0 ≤ x) : θ x ≤ log 4 * x`（`psi_le` 的来源，本次没有直接用）

主项是 `log 4 · x`，修正项带 `log`，在各次根处相对于 `√x` 足够小。

## 3. 证明结构

1. `x ≤ 10⁶` 直接是第二条前提。以下设 `10⁶ < x ≤ 10¹⁰`。
2. 幂比较的通用小引理 `root_bound`：若 `p + q = 1/2` 且 `c ≤ x ^ q`，则 `x ^ p ≤ k · √x`（`k · c = 1`）。
   配合 `le_root_of_pow_le`（`a ^ n ≤ x → a ≤ x ^ (n⁻¹)`，抄自参考拆题）得到
   `x^{1/3} ≤ 0.1√x`、`x^{1/4} ≤ 0.04√x`、`x^{1/6} ≤ 0.01√x`；
   再用 `Real.rpow_le_rpow_of_exponent_le` 得 `x^{1/5} ≤ x^{1/4}`、`x^{1/10} ≤ x^{1/6}`。
3. `log 4 ≤ 1.387`、`log x ≤ 10 · log 10 ≤ 23.1`（`Real.log_two_lt_d9`、`Real.log_five_lt_d9`）。
4. 把 `Chebyshev.psi_le` 用在 `t = √x, x^{1/3}, x^{1/5}`，用 `Real.log_rpow`、`Real.sqrt_eq_rpow`、
   `← Real.rpow_mul` 把 `log t`、`√t` 化成 `x` 的幂，`nlinarith` 收尾。
5. `psi_sub_theta_le_psi_add_psi_add_psi` + 上述各界，`linarith` 得 `ψ x − θ x ≤ 2.76 √x`。
6. `θ x − x = (ψ x − x) − (ψ x − θ x)`，配合 `theta_le_psi` 与第一条前提，`linarith` 两个方向。

### 数值账本（`x ≥ 10⁶`）

| 项 | 界 | 折成 `√x` 的系数 |
|---|---|---|
| `ψ(√x)` | `1.387 √x + 23.1 x^{1/4}` | `1.387 + 23.1 × 0.04 = 2.311` |
| `ψ(x^{1/3})` | `1.387 x^{1/3} + 15.4 x^{1/6}` | `0.1387 + 0.154 = 0.2927` |
| `ψ(x^{1/5})` | `1.387 x^{1/5} + 9.24 x^{1/10}` | `0.05548 + 0.0924 = 0.14788` |
| 合计 | `ψ − θ ≤` | `2.75158 ≤ 2.76` |
| 加 ψ 误差 | `0.94 + 2.76 = 3.70` | `≤ 3.9252` |

余量约 0.22。这里 23.1 / 15.4 / 9.24 分别是 `2 · 23.1 / n` 在 `n = 2, 3, 5` 的值。

幂比较用到的整数不等式（都由 `norm_num` 直接算）：`25⁴ = 390625 ≤ 10⁶`、`100³ = 10⁶`。

## 4. 走不通的路与陷阱

1. **按任务说明的路线**（见第 2 节）：`psi_le_const_mul_self` 的常数是 `log 4 + 4`，不够。
   若只有这条引理，账是 `0.94 + 6.13 > 3.9252`，无解。换成 `psi_le` 才成立。
2. **只在 `x ≥ 9·10⁸` 上借用第二条前提**（此时 `√x ≥ 30000`，可用 h2 给 `θ(√x)` 的上界）：
   想过，但 `x ∈ [10⁶, 9·10⁸]` 上 `√x ∈ [10³, 3·10⁴]` 没有任何关于 `θ(√x)` 的假设，
   仍要回到 Mathlib 的 Chebyshev 界，所以这条路没必要，没有实现。
3. **`Real.log_rpow` 的参数**：这个版本是 `∀ {x}, 0 < x → ∀ y, log (x ^ y) = y * log x`，
   要传 `0 < x`。传 `x ≠ 0`（`hxp.ne'`）会报类型不匹配。
4. **`calc` 里裸写 `Real.log_pow`**：Lean 不会自动应用这个全称命题，报类型不匹配。
   写成 `Real.log_pow _ _` 或 `by rw [Real.log_pow]`。
5. **`one_mul` 与 `mul_one`**：`root_bound` 里 `rw [..., hkc, one_mul]` 找不到 `1 * ?a`，
   化简后是 `x ^ p * 1`，应当用 `mul_one`。
6. **`linarith` 的原子必须语法一致**。这是唯一一次真正的 `linarith` 失败，教训最大：
   - `ψ (x ^ 2⁻¹)` 与 `ψ √x` 对 `linarith` 是两个不同的原子。`hsplit` 用 `hroot2` 改写后，
     `hψ2` 的陈述也必须写成 `Chebyshev.psi √x ≤ …`，否则最后合并时找不到矛盾。
   - 这个错误一开始被**掩盖**了：上面那行 `rw … at h` 因第 3 条报错而失败、`h` 保持原样，
     随后的 `nlinarith` 却靠上下文里的等式 `hroot2`（被拆成两个不等式）侥幸通过，
     直到很后面的 `linarith` 才暴露。**先修第一个错误**，不要被后面「通过了」的步骤误导。
   - 排查方法：把同样的线性组合抽成抽象原子测 `linarith`。抽象版本能过、实际版本不能过，
     就是原子对不上；`set_option trace.linarith true in` 能看到它实际拿到的约束。
7. **`linarith` 默认透明度是 `.reducible`**（`LinarithConfig.transparency`）。
   `(3 : ℝ)⁻¹`（OfNat 形式）与 `((3 : ℕ) : ℝ)⁻¹`（Nat.cast 形式）不保证被认成同一个原子，
   `rw` 也无法在两者之间改写（报「找不到模式」）。做法：交给 `linarith` 的每个 `have`
   都显式写出目标类型（`have h : T := …`，靠 defeq 接受），全文统一用 `(n : ℝ)⁻¹`。
8. **把三个 `hψ` 块合并成对 `n : ℕ` 通用的辅助引理**（草稿 `Variant2`，已放弃）：
   通用引理本身能写（`field_simp` 后还需 `norm_cast; ring` 收尾；`div_eq_inv_mul` 后 `linarith` 可解），
   但实例化后得到的是 Nat.cast 形式，要转回 OfNat 形式才能与其余假设合并：
   - `rw [hroot2] at h` 匹配不到 `x ^ ↑2⁻¹`；
   - `norm_num at h` 会过度规范化，把指数变成 `1 / 3`、系数变成 `1387 / 1000`，
     与其他假设里的 `3⁻¹`、`1.387` 原子对不上，`exact h` 报类型不匹配；
   - 只能对系数做定点改写（`rw [show 46.2 / ((3 : ℕ) : ℝ) = 15.4 by norm_num] at h`），并不省事。
   估算下来行数与三个具体块（各 11 行）相当，于是保留具体写法：更直白，也避开第 7 条。
9. **`ring` / `norm_num` / `nlinarith` 能处理 `(n : ℝ)⁻¹` 型指数**（作为数值系数），
   `congr 1; norm_num` 可以证 `(3:ℝ)⁻¹ * (1/2) = (6:ℝ)⁻¹`，这部分很顺。
   测试时我有两个「失败」其实是测试命题本身写错了（`1/5 + 1/5`、`1/2 + 1/4` 都不是 `1/2`），
   看到 `norm_num` 报 `False` 时先怀疑命题。
10. **枚举模块常量的 `run_cmd`**：用 `env.header.moduleNames.size` 当「当前模块索引」会得到空集
    （直接用 `lean` 跑的文件不在 trusted 列表里，常量没有模块索引）。应筛选
    `(env.getModuleIdxFor? n).isNone` 的常量。

## 5. 给提交环节的提示

- 核验器 `CheckLemma.lean` 要求定理名与模块名相同（一条引理一个文件）。本文件按任务要求
  命名为 `Cut67bb9d0a`；放进分配的模块时只需改这一行名字，陈述与证明不受影响。
- 证明里没有 `match`、没有 `set_option`、没有属性；所有辅助步骤都是证明内的 `have`。

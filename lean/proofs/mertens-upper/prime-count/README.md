# 左端高位子块的 Lean 筛算

`packedHighPrimeCard` 用 Lean 内核证明 $(10^{12},10^{12}+20{,}000]$ 恰有 724 个素数。`BaseBitsAll` 中的位集由 `baseMaskCheckedAll` 核验，覆盖该左端小段所需的奇素数筛基。`PackedSieveSeed` 将位集分治解码，并证明其结果等于逐位解码。[内核核验定理](./PackedSubblock.lean)

在本项目锁定的 Lean 4.36.0 和 Mathlib 下，先将 `.olean` 的输出目录加入 `LEAN_PATH`，再用 `lean -o` 依次编译 `SieveImports`、`VerifiedPrimeCount`、`BaseBitsAll` 和 `PackedSieveSeed`。最后运行 `lean -s 65536 PackedSubblock.lean`。本机复算这一步约用 91 秒，公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

`SieveImports.lean` 从协作仓库的 Apache-2.0 证明中抽取与位筛相关的定义和引理，使用独立命名空间并省略了其他部分。[固定版上游来源](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e55f64b25c0c67ffaa128397db985d1e37bb21a8/lean/Conjectures/Cuts/Taska94d632967570e9e5d4aeac8.lean) · [Apache-2.0 正文](./LICENSE.Apache-2.0)

`BasePrimePages` 将已核验的筛基位集按每页 8,192 位存储。`allPrimeFlag_spec` 证明页内查询在 $n\le1{,}004{,}987$ 时等价于 `Nat.Prime n`。编译这部分时先编译 `PrimeFlagReplay`，再编译 `BasePrimePages`。[素数查询证明](./PrimeFlagReplay.lean)

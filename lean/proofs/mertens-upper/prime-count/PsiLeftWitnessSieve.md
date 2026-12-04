# 首个左端网格块的素数个数上界

`psiLeftPrimeCardUpper_1000000000000_1000004000000` 证明 $(10^{12},10^{12}+4{,}000{,}000]$ 内的素数不超过 144,529 个。证明把区间分成 16 个宽度为 250,000 的子块。每个子块写入一组奇数除数，省去没有筛掉新候选数的除数。Lean 内核逐组复算筛标记、统计剩余候选数并合并各段上界。除数表允许遗漏因子，因为这个核验只需证明每个被划去的候选数都是合数。生成的上界与独立分段筛得到的素数个数相同。[核验原理](./PsiLeftWitnessSieve.lean) · [首块证书](./PsiLeftWitnessFirstGrid.lean)

同一程序在首个宽度为 20,000 的区间上用约 14 秒核验上界 724。宽度为 4,000,000 的首个完整网格块两次复算分别用约 62 秒和 117 秒，证书源文件约 545 kB。公理审计只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

在本项目锁定的 Lean 4.36.0 和 Mathlib 下，将输出 `.olean` 的目录及 Mathlib 依赖加入 `LEAN_PATH`，然后编译筛算引理并重放首块。

```powershell
$proof = 'lean/proofs/mertens-upper/prime-count'
$out = 'lean/scratch/psi-certificate-alternative'
foreach ($module in 'SieveImports', 'VerifiedPrimeCount', 'PsiLeftWitnessSieve') {
    lean -j 1 -o "$out/$module.olean" "$proof/$module.lean"
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
lean -j 1 -s 65536 "$proof/PsiLeftWitnessFirstGrid.lean"
```

从仓库根目录运行生成器可以重建首块证书，或指定另一对偶数端点。三个数值参数依次是左端点、总宽度和子块宽度。生成器无需下载数据。[证书生成器](../../../../scripts/compute/generate_psi_left_witness_sieve.py)

```powershell
python scripts/compute/generate_psi_left_witness_sieve.py 1000000000000 4000000 250000 lean/scratch/psi-certificate-alternative/PsiLeftWitnessRebuilt.lean
```

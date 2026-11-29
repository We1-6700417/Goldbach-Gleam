"""List the short explicit prime-number-theory tasks (psi/theta/Mertens/Lambda sums) with live cuts.
Usage: live_explicit.py DETAILS_DIR OUT_TXT"""
import json, sys, glob, os, re
sys.stdout.reconfigure(encoding="utf-8", errors="replace")
dd, out = sys.argv[1], sys.argv[2]
det = {}
for p in glob.glob(os.path.join(dd, "*.json")):
    t = json.load(open(p, encoding="utf-8")); det[t["id"]] = t
s = lambda i: i.replace("L-goldbach-cut-", "")[:8]
fam = [t for t in det.values() if not (t["proved"] or t["claims_closed"] or t["resolved"]) and len(t["statement"]) <= 460
       and re.search(r"Chebyshev\.(psi|theta)|vonMangoldt|eulerMascheroniConstant", t["statement"])]
fam.sort(key=lambda t: (t.get("route_parent") or "", t["id"]))
L = [f"{len(fam)} explicit short tasks"]
for t in fam:
    live = [c for c in t.get("cuts", []) if c.get("status") == "live"]
    st = t["statement"]
    st = re.sub(r"have x1 : ℝ := Real\.eulerMascheroniConstant \+ ∑' \(x1 : Nat\.Primes\), \(Real\.log \(\(1 : ℝ\) - \(1 : ℝ\) / \(↑\(↑x1 : ℕ\) : ℝ\)\) \+ \(1 : ℝ\) / \(↑\(↑x1 : ℕ\) : ℝ\)\); ", "[M0]; ", st)
    st = st.replace("Real.log (Real.log x2) + x1", "loglog+M0")
    st = st.replace("∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)", "Sum1/p")
    st = st.replace("∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)", "Sum1/p")
    st = st.replace("∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4", "SumLambda")
    st = st.replace("ArithmeticFunction.vonMangoldt", "L").replace("Chebyshev.", "").replace("(x1 : ℝ)", "x").replace("(x2 : ℝ)", "x")
    st = st.replace("(10 : ℝ) ^ (6 : ℕ)", "10^6").replace("(10 : ℝ) ^ (8 : ℕ)", "10^8").replace("(10 : ℝ) ^ (9 : ℕ)", "10^9").replace("(10 : ℝ) ^ (10 : ℕ)", "10^10")
    st = st.replace("(10 : ℝ) ^ (11 : ℕ)", "10^11").replace("(10 : ℝ) ^ (12 : ℕ)", "10^12").replace("(10 : ℝ) ^ (14 : ℕ)", "10^14").replace("(10 : ℝ) ^ (15 : ℕ)", "10^15")
    st = st.replace("(10 : ℝ) ^ (17 : ℕ)", "10^17").replace("(10 : ℝ) ^ (19 : ℕ)", "10^19").replace("(10 : ℕ) ^ (11 : ℕ)", "10^11").replace("(10 : ℕ) ^ (12 : ℕ)", "10^12")
    st = st.replace("Real.sqrt x1", "sqrt(x)").replace("Real.log x1", "log(x)").replace("Real.sqrt ↑x1", "sqrt(x)").replace("Real.log ↑x1", "log(x)")
    L.append(f"{s(t['id'])} d={t.get('depth')} pts={t.get('points')!s:>4} cl={t.get('active_claims',0)} takes={t.get('takes_cuts')} live={len(live)} :: {st[:300]}")
    for c in live:
        L.append("        -> " + str([s(i) for i in c.get("children", [])]) + " by " + str(c.get("handle")))
open(out, "w", encoding="utf-8").write("\n".join(L))
print(len(fam), "->", out)

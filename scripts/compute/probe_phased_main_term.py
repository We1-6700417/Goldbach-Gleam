"""Floating-point probe of the phased main term on log x in (27.63, 29.93].

Diagnostic only: public zero centres from Task7beeddf, no directed rounding.
psi(x) - x ~ -2 sum_{gamma>0} Re(x^{i gamma}/rho) + tail, normalised by sqrt(x).
"""
import sys
from math import cos, exp, log, sin
import numpy as np
sys.path.insert(0, 'scripts/compute')
from mertens_old_zero_box_tail import CENTER_WIDTH, HEIGHT_SCALE, ZERO_COUNT, unpack

src = open('lean/gp-7e2611df/lean/Conjectures/Cuts/Task7beeddf299b6c1a134d9ee3f.lean', encoding='utf-8').read()
centres = unpack(src, 'ordTLit', CENTER_WIDTH, ZERO_COUNT)
g = np.array([c / HEIGHT_SCALE for c in centres if c > 0])
coef = 1.0 / (0.25 + g * g)
print('positive ordinates:', len(g), 'max ~', round(float(g.max()), 1))

def main(L):
    L = np.atleast_1d(np.asarray(L, dtype=float))
    ph = np.outer(L, g)                       # gamma * log x
    return -2.0 * ((0.5 * np.cos(ph) + g * np.sin(ph)) * coef).sum(axis=1)

def allowance(L):
    return 6.836e-6 * np.exp(L / 2) - 1.12

L0, L1 = log(10**12), log(10**13)
step = 1e-4
Ls = np.arange(L0, L1 + step / 2, step)
s = main(Ls)
a = allowance(Ls)
slack = a - s
i = int(np.argmin(slack))
print(f'grid points: {len(Ls)}, main term range: [{s.min():.3f}, {s.max():.3f}]')
print(f'allowance range: [{a.min():.3f}, {a.max():.3f}]')
print(f'least slack (allowance - main): {slack[i]:.3f} at log x = {Ls[i]:.4f}, main = {s[i]:.3f}, allowance = {a[i]:.3f}')
d = np.abs(np.diff(s))
print(f'max |main(L+h)-main(L)| for h = 1e-4: {d.max():.4f}')
for h in (2e-4, 5e-4, 1e-3, 2e-3):
    m = int((L1 - L0) / h)
    Lk = L0 + h * np.arange(m + 1)
    dk = np.abs(main(Lk + h) - main(Lk))
    print(f'  h = {h:g}: max one-step change {dk.max():.3f}, rows over the range {m}')
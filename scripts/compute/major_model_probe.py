"""Numerical sanity probe for the continuous q<=105 major-arc model.

This is heuristic only.  Integer phases are reduced modulo q before floating
point evaluation, and Simpson meshes are chosen fine enough for the sinc tails.
The output is normalized by H.
"""
import math

H = 10**18
L = 13 * 2**58
C = 4 * H
B = 105
loJ = L / H - 1
hiJ = 3.5


def V(lo, hi, u):
    if abs(u) < 1e-10:
        return hi - lo
    z = 2j * math.pi * u
    return (complex(math.cos(2*math.pi*hi*u), math.sin(2*math.pi*hi*u)) -
            complex(math.cos(2*math.pi*lo*u), math.sin(2*math.pi*lo*u))) / z


def ramanujan(q, a):
    return sum(complex(math.cos(2*math.pi*a*b/q),
                       math.sin(2*math.pi*a*b/q)).real
               for b in range(1, q+1) if math.gcd(b, q) == 1)


def simpson_integral(n, rad):
    # A fixed mesh is sufficient for this bounded oscillatory probe.  The
    # parity correction makes N even as required by composite Simpson's rule.
    N = max(2000, 40 * math.ceil(rad))
    if N % 2:
        N += 1
    h = 2 * rad / N

    def f(u):
        val = (V(.5, 1, u) * V(loJ, hiJ, u) *
               complex(math.cos(-2*math.pi*(n/H)*u),
                       math.sin(-2*math.pi*(n/H)*u)))
        return val.real

    total = f(-rad) + f(rad)
    for i in range(1, N):
        total += (4 if i % 2 else 2) * f(-rad + i*h)
    return total * h / 3


def calc(n):
    out = 0.0
    details = []
    for q in range(1, B + 1):
        units = [a for a in range(1, q + 1) if math.gcd(a, q) == 1]
        phi = len(units)
        integral = simpson_integral(n, B / q)
        qout = 0.0
        for a in units:
            # n is an integer.  Reducing n*a modulo q avoids catastrophic
            # loss of phase precision from converting n~10^18 to a float.
            residue = (n * a) % q
            phase = complex(math.cos(-2*math.pi*residue/q),
                            math.sin(-2*math.pi*residue/q))
            cqa = ramanujan(q, a)
            qout += (cqa / phi)**2 * (phase * integral).real
        out += qout
        if abs(qout) > 0.01:
            details.append((q, qout))
    return out, details


if __name__ == "__main__":
    for n in (L, ((L + C) // 2) // 2 * 2, C - 2):
        value, details = calc(n)
        print(f"n={n} normalized={value:.12f}")
        print("  large q-contributions", sorted(details,
              key=lambda item: -abs(item[1]))[:12])

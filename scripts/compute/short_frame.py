"""Rational kernel and moment bounds for docs/findings/short-frame.md.

The Guinand-Weil step and the analytic estimates are proved on paper.
All comparisons here use exact fractions; square roots are rounded upward.
"""
from fractions import Fraction as Q
from math import factorial, isqrt, prod
from functools import lru_cache
from short_signed import PL, PU, P, pi_bounds, cos, sin, T
from mixed_model import H, check, weight, SMALL, certificate
from major105 import PRIMES
from prime_plus_three import exp_lower, exp_upper
from signed_density import weighted_moment

T0 = T-10**6
Z = T-500000
TAU = 1055000
PAD = 15015
S = 600
D = Q(TAU,H)
M = 10**6
NEAR = Q(1,10**5)
FREE = PRIMES[1:]


def up(x):
    return -((-x)//1)


def sqrt_up(x):
    return Q(isqrt(x*10**24//1)+1,10**12)


def frame():
    # The spectral cutoff is built from sinc(x/64)^16.
    check(2*(1-Q(1,6*64**2))**16 > 1)
    check(exp_upper(Q(1,2)/64)<Q(65,64))
    def far(x):
        return Q(2*65**16,15*x**15)
    check(far(500000)<Q(1,10**54))
    # At t=T+u, the count of positive ordinates is <=16+5t+t^2/T.
    # Dyadic ranges 2^j*500000 <= |gamma|-Z < 2^(j+1)*500000.
    check(16+5*(T+10**6)+Q((T+10**6)**2,T) < 10**14)
    check(2*10**14*far(500000)/(1-Q(1,2**13)) < Q(1,10**30))
    check(exp_lower(Q(694,1000))>2)
    check(exp_upper(Q(694,2000))<Q(142,100))
    check(2*Q(694,1000)*Q(142,100)*Q(1001,1000)<2)
    check(2*Q(694,1000)/Q(1414,1000)<1 and Q(1414,1000)**2<2)
    check(exp_upper(Q(1,4))<Q(3,2))
    # Digamma cost on |t|<=T.
    check(exp_lower(Q(2699,200))**2 > (T+1)/(2*PL))
    check(exp_lower(16)>10**6)
    # Outside T use log bound <= |t| and integrate the cutoff tail.
    check(far(500000)*500000*2*(T+500000) < Q(1,10**20))
    check(2*Q(694,1000)/Q(1414,1000)+2+27+Q(1,10**5)<30)


@lru_cache(None)
def sieve(j,k):
    if not j or not k:
        return k,k
    p = PRIMES[j-1]
    lo,hi = sieve(j-1,k)
    return max(0,lo-sieve(j-1,(k+p-1)//p)[1]),hi-sieve(j-1,k//p)[0]


def general():
    pi_bounds()
    frame()
    check(sieve(len(PRIMES),2*PAD)[1] == 4315)
    # Centered sampling variance.
    cap = Q(43*4315,2*PAD)
    check(cap < Q(6179,1000))
    check((cap-2)*(Q(1,2)+NEAR)+Q(1,2)<Q(259,100))
    check(Q(694,1000)*Q(142,100)<1)
    # Sharp cutoff T0 fits all widths. Constants for the Gaussian tail.
    gap = T0*D-PU
    check(S*S*gap**2/2 > 90 and S*S*gap*D > Q(1,10**9))
    check(exp_lower(15)**6>10**38)
    check(2*D*T < 7)
    # Terms of the explicit formula.
    check(20**2*2500/D < (2*10**9)**2)
    check(Q(601,100)*2*10**9/(TAU*700000000)<Q(2,10**5))
    check(2*(8+Q(43,10)*T)*D*5000/Q(700000000)<Q(21,10**5))
    check(2*D*5000 < Q(1,10**7))
    check(2*D*3*(TAU+1)<1)
    # Integral of the signed error by parts.
    check(exp_lower(15)**2>T)
    inverse_sum = 2*(2*13+5+8+Q(43,10)*30)
    check(36*inverse_sum*10**9 < Q(2,10**5)*H)
    # Stieltjes variation allowance.
    check(7*(2*7*16+2*49*4*4*S) < 7*10**6)
    check(16*2*D*(7*10**6+1000) < Q(1,1000))
    check(6/(105*PL**2)+Q(8,10**6)<Q(58,10000))
    check(PL/106-(PU/106)**3/6 > Q(296,10000))
    check(26*Q(2,TAU)/Q(296,10000)+26*2*PU*3000000*105/H*3 < Q(17,10000))
    check(Q(2,TAU)*2*10**9*(2*3000000+1)*43/H<Q(1,M))
    check(Q(2*4000000+4*10**9,H)<NEAR)


@lru_cache(None)
def waves():
    # Midpoint sine and cosine with small rational outward allowances below.
    n = 2048
    def approx(x):
        return Q(x*10**12//1,10**12)
    check(PU**22/factorial(22)<Q(1,10**10))
    a = []
    for j in range(n):
        x = P*Q(2*j+1,2*n)
        a.append((x,approx(cos(x)),approx(sin(x)),PU*Q(j+1,n)))
    return a


@lru_cache(None)
def envelope(j):
    v = Q(j,1000)
    if v==1:
        return PU/4
    g = (abs(cos(P*v/2))+Q(8,M))/abs(1-v*v)
    return min(1,Q(up(g*10**10),10**10))


def kernels(r):
    a,b = 1-1/r**2,1+1/r**2
    check(1<r<=Q(11,4) and (r*1000).denominator==1)
    check((PU*r/2)**22/factorial(22)<Q(1,M))
    check((PU-PL)*r/4+Q(1,M)<Q(8,M))
    area = sum((1-(Q(j,1000)/r)**2)*envelope(j)**2/500
               for j in range(int(r*1000)))
    w = Q(TAU+1,TAU)*area+Q(2,TAU)
    check(w<3)
    check(a*PL**2/4>b-a and a*PU**2/4<4)
    check(PU/4*(a*PU+b)<4 and PU/4*(a*PU+b-a)<4)
    check(PU/4*(a*PU+abs(2*a-b))<5)
    check((2*a*PU+b)/4<3 and (2*a*PU+b-a)/4<3)
    i0,i1 = Q(0),Q(0)
    n = len(waves())
    for x,c,s,hi in waves():
        rad = PU/(2*n)+Q(5,M)
        k = abs(P/4*(a*(P-x)*c+b*s))+4*rad+Q(16,M)
        kp = abs(P/4*(-a*(P-x)*s+(b-a)*c))+5*rad+Q(16,M)
        i0 += k**2*PU/n
        i1 += (hi**2+Q(1,S*S))*kp**2*PU/n
    k0 = PL**2*a/4-Q(2,S*S)
    return (Q(k0*M//1,M),*(Q(up(z*M),M) for z in (w,i0,i1)))


def count(gain, factor, m, k):
    # For B successes, gain*tau/2 <= factor * B^(1-1/k) * (m Bk)^(1/k).
    q = (gain*TAU/(2*factor))**k/(m*weighted_moment(FREE,k,m))
    lo, hi = 0,m
    while hi-lo>1:
        mid = (hi+lo)//2
        if mid**(k-1)<q:
            lo = mid
        else:
            hi = mid
    check(lo**(k-1)<q<=hi**(k-1))
    return hi


def joint():
    check(prod(1+weight(p,False) for p in FREE)>Q(66,100))
    check(Q(91,100)*Q(66,100)*H>Q(176335,100)*340600000000000)
    for mask in range(8):
        selected = tuple(p for j,p in enumerate(SMALL) if mask & (1<<j))
        lower, lam = certificate(selected,True,Q(91,100)*Q(500,499))
        slack = lower+Q(247,1000)
        check(slack>Q(28,1000))
        print('  major margin, class, tangent:',slack*M//1,selected,lam)


def verify(r,m,k,expected):
    check(PAD+r*(TAU+1)<m-1<=3000000 and m%2==1)
    k0,w,i0,i1 = kernels(r)
    F = sqrt_up(Q(30,TAU))*(sqrt_up((Q(86,10)*i0+Q(1,1000))/2)
           +(2-Q(14142,10000))*sqrt_up(Q(86,10)*i1+Q(1,1000)))
    check(Q(14142,10000)**2<2)
    F = Q(up(F*M),M)
    err = 2*(F*sqrt_up(Q(259,100))+Q(2,10**5))
    mass = (1-2*NEAR)*(k0-Q(3,10**4))-err-Q(1,M)
    mass = Q(mass*M//1,M)
    gain = mass-Q(7558,10000)*w-Q(17,10000)
    gain = Q(gain*M//1,M)
    print('r, length, k:',r,m,k)
    print('  K0 w I0 I1 F err mass gain in millionths:',
          *(int(x*M) for x in (k0,w,i0,i1,F,Q(up(err*M),M),mass,gain)))
    n = count(gain,Q(558,100),m,k)
    print('  count by absolute cap, moment:',int(gain*TAU/2/Q(105,4))+1,n)
    check(n == expected)
    if r==Q(11,4):
        check(count(gain-Q(1,10)*w,Q(558,100),m,k)==4950)
        check(count(gain-Q(15,100)*w,Q(558,100),m,k)==923)
    # Additional test: actual mass beats a multiple of F_105 pointwise.
    w0 = prod(Q(p,p-1) for p in FREE)
    check(w0<5)
    for alpha in (Q(9,10),Q(91,100),Q(92,100)):
        extra = mass-alpha*(w+Q(10,TAU))
        if extra>0:
            reduced = Q(extra*M//1,M)
            n = count(reduced,Q(567,100)-alpha,m,k)
            print('  beats finite product times',alpha,'gain and count:',extra*M//1,n)
            if alpha==Q(91,100):
                check(n>=793)


if __name__ == '__main__':
    general()
    joint()
    verify(Q(153,100),1630001,16,312)
    verify(Q(186,100),1980001,14,7609)
    verify(Q(11,4),2920001,15,13682)

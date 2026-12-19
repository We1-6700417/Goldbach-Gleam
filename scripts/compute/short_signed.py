"""Rational checks for the short-interval signed inequality, including the kernel.

No zero ordinates are read: the analytic and published inputs are documented
in docs/findings/short-signed.md. Integer rounding in this file is outward.
"""
from fractions import Fraction as Q
from math import factorial, gcd
from mixed_model import check, H
from prime_plus_three import exp_lower

PL, PU = Q(314159, 100000), Q(314160, 100000)
P = Q(PL+PU, 2)
T = 3*10**12
S = 80
R = Q(9, 5)
A, B = 1-1/R**2, 1+1/R**2
TAU = 1100000
GAP = 1982000
PAD = 1155
DELTA = Q(TAU, H)


def atan(x, n):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))


def pi_bounds():
    # Machin, even numbers of terms underestimate.
    check(PL < 16*atan(Q(1, 5), 8)-4*atan(Q(1, 239), 5))
    check(PU > 16*atan(Q(1, 5), 9)-4*atan(Q(1, 239), 4))


def cos(x):
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(11))


def sin(x):
    return sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(11))


def integrals():
    # g(v)=cos(pi*v/2)/(1-v^2) on [0,R]. g is decreasing and nonnegative.
    # Use an upper bound for |cos| and left hand intervals. Ignore Gaussian.
    check(PU**22/factorial(22) < Q(1, 10**10))
    area = Q(0)
    for j in range(1800):
        v = Q(j, 1000)
        if v == 1:
            g = PU/4
        else:
            g = min(1, (abs(cos(P*v/2))+Q(6, 10**6))/abs(1-v*v))
        area += (1-v*v/R**2)*g*g/500
    width = (TAU+1)*R+PAD
    w = Q(TAU+1, TAU)*area+Q(2*(PAD+1), TAU)
    print("area and weight ceilings (millionths):",
          *(-((-x*10**6)//1) for x in (area,w)))
    check(w < Q(1846,1000) and width < GAP)
    # K(t)=pi/4*(A*(pi-t)cos(t)+B*sin(t)) for 0<=t<=pi.
    # Use midpoints with pi replaced by its center. On [0,pi], |K'|<=4,
    # |K''|<=5 in the interior, and |partial_pi K|, |partial_pi K'|<=3.
    check(PU/4*(A*PU+B)<3)
    check(PU/4*(A*PU+B-A)<4 and PU/4*(A*PU+abs(2*A-B))<5)
    check((2*A*PU+B)/4<3 and (2*A*PU+B-A)/4<3)
    N = 2048
    i0, i1 = Q(0), Q(0)
    for j in range(N):
        x = P*Q(2*j+1, 2*N)
        c, s = cos(x), sin(x)
        k = abs(P/4*(A*(P-x)*c+B*s))
        kp = abs(P/4*(-A*(P-x)*s+(B-A)*c))
        rad = PU/(2*N)+Q(5, 10**6)
        hi = PU*Q(j+1, N)
        k += 4*rad+Q(16,10**6)
        kp += 5*rad+Q(16,10**6)
        i0 += k**2*PU/N
        i1 += (hi*hi+Q(1,S*S))*kp**2*PU/N
    print("two norm squares, ceilings (millionths):",
          *(-((-x*10**6)//1) for x in (i0,i1)))
    check(max(i0,i1) < Q(449,100))
    check(PU**2/4*A < 2)
    check(PL**2/4*A-Q(1,S*S)>Q(1705,1000))


def zero_costs():
    # Local zero counting and a sinc-square majorant in the log coordinate.
    check(exp_lower(15)**2 > T and exp_lower(Q(7,2)) > 30)
    check(Q(112,1000)*30+Q(12567,100000)*Q(7,2)+Q(377417,100000) < 8)
    check(exp_lower(Q(27,2))**2 > T/(2*PL))
    check(Q(27,2)/PL < Q(43,10))
    check(exp_lower(Q(694,1000))>2)
    b = Q(23,10)
    c = 1-(b*Q(347,1000))**2/6
    frame = PU/b*(16+Q(86,10)*b)/c**2
    print("frame ceil (thousandths):", -((-frame*1000)//1))
    check(frame < 63)
    # High zeros have Gaussian transform decay even at the smallest scale.
    gap = T*DELTA-PU
    check(S*S*gap**2/2 > 78 and S*S*gap*DELTA > Q(1,10**9))
    check(exp_lower(13)**6>10**33)
    # For t=T+u the positive zero count up to t is at most 16+5t+t^2/T.
    lam = 10**9
    check(8*Q(16+5*(T+lam)+T+2*lam+Q(2*lam**2,T),10**33) < Q(1,10**12))
    # For g(s)=K_S^2 or s^2(K_S')^2 a variation bound of 2000000
    # suffices in the Stieltjes integral against the zero count.
    check(2*DELTA*T < 7)
    check(7*(2*7*16+2*49*4*320)<2*10**6)
    check(Q(86,10)*Q(449,100)+16*2*DELTA*(2*10**6+1000) < Q(861,100)*Q(45,10))
    # Variation of the spectral coefficients as log y moves over log 2.
    check(Q(14142,10000)**2 < 2 < Q(14143,10000)**2)
    check(63*Q(861,100)*Q(45,10)/DELTA*(2-Q(14142,20000))**2 < 61000000**2)
    phi = sum(gcd(k,2*PAD)==1 for k in range(2*PAD))
    check(phi == 480)
    loss2 = Q(4*61000000**2,H)*Q(50001,10**5)*Q(43*phi,2*PAD)
    check(loss2 < Q(258,1000)**2)
    check(2*(8+Q(43,10)*T)*2*DELTA*1000/Q(700000000)<Q(1,10**4))
    check(Q(601,100)*10**11/(TAU*700000000)<Q(8,10**4))
    check(20**2 * 400 / DELTA < 10**22)
    check(2*DELTA*R*(TAU+1)<1)


def conclusion():
    # Continuous model for d=1,2. Uniform over all even offsets.
    check(6/(105*PL**2)+Q(8,10**6)<Q(58,10000))
    check(Q(50001,10**5)*Q(4145,100)*Q(75301,10**5)*Q(4271,100)<26**2)
    check((PL/106-(PU/106)**3/6)>Q(29,1000))
    check(26*Q(2, TAU)/Q(29,1000)+26*2*PU*GAP*105/H*Q(1846,1000)
          <Q(17,10000))
    check(Q(2,TAU)*2*10**9*(2*GAP+1)*43/H<Q(1,10**6))
    check(Q(1,2)-Q(2*3000000+4*10**9,H)>Q(49999,100000))
    mass = 2*Q(49999,100000)*Q(1703,1000)-Q(258,1000)-Q(1,10**6)
    check(mass > Q(14449,10000))
    check(Q(14449,18460) > Q(7827,10000) > Q(176335,100)*443*10**12/H)
    gain = Q(14449,10000)-Q(1846,1000)*Q(7558,10000)-Q(17,10000)
    print("signed weighted surplus floor (millionths):", gain*10**6//1)
    check(gain > Q(47,1000))
    check(Q(47,1000)*TAU/2/Q(105,4)>980)


if __name__ == '__main__':
    pi_bounds()
    integrals()
    zero_costs()
    conclusion()

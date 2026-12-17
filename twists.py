"""Deterministic illustration with two individual rational points.

There is no assumption that either point generates a Mordell-Weil group.
For p = -1 mod 92 both CM curves have p+1 points by pairing x with -x.
The p=3 case and the bad primes are outside the sample.
"""
from math import isqrt
def points(a, b, p):
    squares = {}
    for y in range(p):
        squares.setdefault(y*y % p, []).append(y)
    return [None] + [(x, y) for x in range(p)
                     for y in squares.get((x**3 + a*x + b) % p, [])]

def add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    X, Y = Q
    if x == X and (y+Y) % p == 0:
        return None
    if x == X:
        m = (3*x*x+a) * pow(2*y, -1, p) % p
    else:
        m = (y-Y) * pow(x-X, -1, p) % p
    u = (m*m-x-X) % p
    return (u, (m*(x-u)-y) % p)

def mul(n, P, a, p):
    R = None
    while n:
        if n & 1:
            R = add(R, P, a, p)
        P = add(P, P, a, p)
        n >>= 1
    return R



def primes_to(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = bytes(2)
    for n in range(2,isqrt(limit)+1):
        if sieve[n]:
            sieve[n*n::n] = bytes(1+(limit-n*n)//n)
    return sieve

def run(bound):
    sieve = primes_to(bound)
    curves = [(-25, (-4,6)), (-36, (-3,9))]
    for a,(x,y) in curves:
        if y*y != x**3 + a*x:
            raise ValueError("point off curve")
    counts = {23: [0]*4, 529: [0]*4}
    witness = {}
    for p in range(91,bound+1,92):
        if not sieve[p]:
            continue
        if p < 3000:
            for a,_ in curves:
                if len(points(a,0,p)) != p+1:
                    raise ArithmeticError("order mismatch")
        for m,table in counts.items():
            if (p+1)%m:
                continue
            mask = 0
            for j,(a,(x,y)) in enumerate(curves):
                Q = mul((p+1)//m, (x%p,y%p), a, p)
                if Q is None:
                    mask |= 1 << j
                elif m==23 and j not in witness:
                    if mul(23,Q,a,p) is not None:
                        raise ArithmeticError("bad witness")
                    witness[j] = (p,Q)
            table[mask] += 1
    if len(witness)!=2:
        raise ArithmeticError("missing indivisibility witness")
    print("Nonzero [N_p/23]P witnesses (point index to (p,Q))",witness)
    print("Cutoff",bound,"with p congruent to -1 modulo 92")
    for m,table in counts.items():
        n=sum(table)
        print("m =", m, "eligible",n,"neither, first only, second only, both",table)
        print("Pass counts",table[1]+table[3],table[2]+table[3],"joint",table[3])
        print("Limiting proportions times sample size",round(n/m,3),"each and",round(n/(m*m),3),"joint")

if __name__=="__main__":
    run(10_000_000)

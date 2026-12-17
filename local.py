"""Finite checks for halving and the divisibility criterion in Section 5."""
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

def main():
    ntwo = n23 = n529 = 0
    for p in range(5, 601):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        squares = {x*x % p for x in range(p)}
        for a in range(-4, 5):
            for b in range(-3, 4):
                if not (4*a**3+27*b*b) % p:
                    continue
                pts = points(a, b, p)
                n = len(pts)
                roots = [x for x, y in pts[1:] if not y]
                if len(roots) == 3:
                    lhs = {mul(2, P, a, p) for P in pts}
                    rhs = {P for P in pts if P is None or
                           all((P[0]-t) % p in squares for t in roots)}
                    if lhs != rhs:
                        raise ValueError((a, b, p, 'halving'))
                    ntwo += 1
                if p % 23 not in (0, 1) and n % 23 == 0:
                    lhs = {mul(23, P, a, p) for P in pts}
                    rhs = {P for P in pts if mul(n//23, P, a, p) is None}
                    if lhs != rhs:
                        raise ValueError((a, b, p, '23-division'))
                    n23 += 1
                    n529 += n % 529 == 0
    print(f'Halving cases {ntwo}, 23-division cases {n23}, 529 | N cases {n529}.')

if __name__ == '__main__':
    main()

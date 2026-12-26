#!/usr/bin/env python3
"""Independent rational intervals, using no Gamma library or random inputs.

J = 2 integral_0^1 (1+x^4)^(-1/2) dx by inversion.
Expand (1-(1-x^4)/2)^(-1/2). The integrated terms satisfy
t_0=1, t_i/t_(i-1)=(2i-1)/(4i+1), by integration by parts.
The ratio is below 1/2, so the omitted tail is bounded by the last term.
Machin's identity and alternating remainders bound pi.
The identities in this script are a numerical check, separate from Lean.
"""
from fractions import Fraction as Q
from math import isqrt
import argparse


def atan_inverse(n, terms):
    s = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(terms))
    t = s + Q((-1)**terms, (2*terms+1)*n**(2*terms+1))
    return min(s, t), max(s, t)


def root(a, deg, scale):
    assert a >= 0 and deg in (2, 4)
    m = isqrt(int(a * scale**deg))
    if deg == 4:
        m = isqrt(m)
    x, y = Q(m, scale), Q(m+1, scale)
    assert x**deg <= a < y**deg
    return x, y


def decimal_bound(f, scale, upper=False):
    m = -int((-f * scale).__floor__()) if upper else int(f * scale)
    return f"{m//scale}.{str(m % scale).zfill(len(str(scale))-1)}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--terms", type=int, required=True)
    parser.add_argument("--digits", type=int, required=True)
    args = parser.parse_args()
    assert args.terms > 0 and args.digits >= 10
    scale = 10**(args.digits+8)
    lo5, hi5 = atan_inverse(5, args.terms)
    lo239, hi239 = atan_inverse(239, args.terms)
    p, P = 16*lo5 - 4*hi239, 16*hi5 - 4*lo239
    t = s = Q(1)
    for i in range(1, args.terms+1):
        t *= Q(2*i - 1, 4*i + 1)
        s += t
    a, b = root(Q(2), 2, scale)
    j, J = a*s, b*(s+t)
    c, C = j/(24*P**2), J/(24*p**2)
    k = root((16*p)**3*(4*p/3), 4, scale)[0]
    K = root((16*P)**3*(4*P/3), 4, scale)[1]
    print(f"terms={args.terms} digits={args.digits}")
    for name, low, high in [("pi", p, P), ("J", j, J), ("1/d coefficient", c, C),
                            ("atomic scale", k, K), ("r_s^(3/4) coefficient", k*c, K*C)]:
        assert 0 < low < high and (high-low) * 10**args.digits < 1
        print(name, decimal_bound(low, 10**args.digits),
              decimal_bound(high, 10**args.digits, True))
    # Verify the ten-place rounded decimal value 0.2113930862 of the atomic coefficient.
    mid, half_ulp = Q("0.2113930862"), Q(1, 2*10**10)
    assert mid - half_ulp < k*c < K*C < mid + half_ulp


if __name__ == "__main__":
    main()

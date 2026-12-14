#!/usr/bin/env python3
"""
50-digit mpmath independent cross-check for:
  Resolution of Karp's 2012 Conjectures on Rising-Factorial Toeplitz Polynomials.
"""

from fractions import Fraction
import inspect
import random
import mpmath as mp

from verify_zero_float import (
    binom,
    build_Q_exact_Q,
    univ_to_desc_Q,
)


def mp_from_fraction(q: Fraction) -> mp.mpf:
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


def eval_poly_mp(coeffs_desc, z):
    acc = mp.mpc(0)
    for c in coeffs_desc:
        acc = acc * z + c
    return acc


def check_counterexample_roots():
    mp.mp.dps = 55
    cases = [
        ("Q_12^{1,100} (ramp, 1/10)", 12, Fraction(1), Fraction(100), Fraction(0), "ramp", Fraction(1, 10)),
        ("Q_14^{1,100} (2-Poch, 1/300)", 14, Fraction(1), Fraction(100), Fraction(0), "quad", Fraction(1, 300)),
        ("P_15^2 (ramp, 1/50)", 15, Fraction(1), Fraction(1), Fraction(-1), "ramp", Fraction(1, 50)),
        ("P_16^2 (2-Poch, 1/600)", 16, Fraction(1), Fraction(1), Fraction(-1), "quad", Fraction(1, 600)),
        ("Q_17^{1,1} (ramp, 1/100)", 17, Fraction(1), Fraction(1), Fraction(0), "ramp", Fraction(1, 100)),
        ("Q_18^{1,1} (2-Poch, 1/1200)", 18, Fraction(1), Fraction(1), Fraction(0), "quad", Fraction(1, 1200)),
    ]
    for label, n, alpha, beta, shift, kind, lam in cases:
        if kind == "ramp":
            g = [
                Fraction(1, 4) if (k == 0 or k == n) else Fraction(1) + lam * Fraction(min(k, n - k) - 1)
                for k in range(n + 1)
            ]
        else:
            g = [
                Fraction(1, 4) if (k == 0 or k == n) else Fraction(1) + lam * Fraction(k * (n - k))
                for k in range(n + 1)
            ]
        poly = build_Q_exact_Q(n, g, alpha, beta, shift)
        coeffs_q = univ_to_desc_Q(poly)
        coeffs_mp = [mp_from_fraction(c) for c in coeffs_q]
        if "asc" in inspect.signature(mp.polyroots).parameters:
            roots = mp.polyroots(list(reversed(coeffs_mp)), maxsteps=800, extraprec=60, asc=True)
        else:
            roots = mp.polyroots(coeffs_mp, maxsteps=800, extraprec=60)
        assert len(roots) == n - 2
        rhp_roots = [r for r in roots if r.real > mp.mpf("1e-4")]
        assert len(rhp_roots) >= 2, f"{label}: expected conjugate pair in RHP, got {len(rhp_roots)}"
        top = max(rhp_roots, key=lambda r: r.real)
        # Verify residual |P(top)| / (scale) < 1e-40
        res = abs(eval_poly_mp(coeffs_mp, top))
        scale = sum(abs(c) * (abs(top) ** (len(coeffs_mp) - 1 - i)) for i, c in enumerate(coeffs_mp))
        assert res / scale < mp.mpf("1e-40"), f"{label}: large residual {res / scale}"
        print(f"  [HP] {label}: Re(z_max) = +{mp.nstr(top.real, 18)}, Im = {mp.nstr(abs(top.imag), 18)}, rel_res < 1e-40")


def check_phase_constants_hp():
    mp.mp.dps = 55
    pi = mp.pi
    s2 = mp.sqrt(2)
    c_star = 1 / (2 * s2)
    kap_int = mp.quad(lambda u: mp.atan(c_star / u), [0, mp.mpf("0.5")]) - mp.quad(
        lambda u: mp.atan(c_star / u), [mp.mpf("0.5"), 1]
    )
    kap_exact = mp.atan(s2 / 2) - mp.atan(s2 / 4)
    kap_alt = mp.atan(s2 / 5)
    assert abs(kap_int - kap_exact) < mp.mpf("1e-45")
    assert abs(kap_exact - kap_alt) < mp.mpf("1e-45")

    phi16 = sum(mp.atan(mp.mpf(12) / (2 + j)) - mp.atan(mp.mpf(6) / (1 + j)) for j in range(14))
    phi18 = sum(mp.atan(mp.mpf(16) / (4 + j)) - mp.atan(mp.mpf(8) / (2 + j)) for j in range(16))
    assert phi16 > pi + mp.mpf("0.007")
    assert phi18 > pi + mp.mpf("0.116")
    assert 7 * pi / (2 * kap_exact) < mp.mpf("39.9")
    assert (mp.atan(s2 / 4) - kap_exact) / kap_exact < mp.mpf("0.233")
    print(f"  [HP] kappa(c*) = {mp.nstr(kap_exact, 30)}")
    print(f"  [HP] Phi_16^(0)(6) - pi = {mp.nstr(phi16 - pi, 20)}")
    print(f"  [HP] Phi_18^(1)(8) - pi = {mp.nstr(phi18 - pi, 20)}")


def check_random_majorization_hp():
    """Stress-test Generalized Majorization & Karp Conjecture 1 on 40 random strictly LC sequences."""
    mp.mp.dps = 55
    rng = random.Random(20261214)

    def poch_poly_mp(shift, k):
        coeffs = [mp.mpf(1)]
        for j in range(k):
            s = shift + j
            nxt = [mp.mpf(0)] * (len(coeffs) + 1)
            for i, c in enumerate(coeffs):
                nxt[i] += c
                nxt[i + 1] += c * s
            coeffs = nxt
        return coeffs

    def mul_poly_mp(p, q):
        out = [mp.mpf(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    for trial in range(40):
        n = rng.randint(3, 10)
        # Generate strictly log-concave sequence via positive second differences
        diffs = [mp.mpf(rng.randint(1, 5)) / mp.mpf(10) for _ in range(n - 1)]
        h = [mp.mpf(0), mp.mpf(rng.randint(-3, 3)) / mp.mpf(5)]
        for k in range(1, n):
            h.append(2 * h[k] - h[k - 1] - diffs[k - 1])
        f = [mp.exp(v) for v in h]
        for k in range(1, n):
            assert f[k] ** 2 > f[k - 1] * f[k + 1]
        # Random majorized pair: 0 <= b2 < b1 <= a1 < a2 with a1 + b1 = a2 + b2
        b2 = mp.mpf(rng.randint(0, 5)) / mp.mpf(3)
        delta_in = mp.mpf(rng.randint(1, 5)) / mp.mpf(3)
        b1 = b2 + delta_in
        gap = mp.mpf(rng.randint(0, 5)) / mp.mpf(3)
        a1 = b1 + gap
        a2 = a1 + delta_in
        # Compute sum_{k=0}^n C(n,k) f_k f_{n-k} [(x+a1)_k(x+b1)_{n-k} - (x+a2)_k(x+b2)_{n-k}]
        tot = [mp.mpf(0)] * (n + 1)
        for k in range(n + 1):
            w = f[k] * f[n - k] * binom(n, k)
            p1 = mul_poly_mp(poch_poly_mp(a1, k), poch_poly_mp(b1, n - k))
            p2 = mul_poly_mp(poch_poly_mp(a2, k), poch_poly_mp(b2, n - k))
            for i in range(n + 1):
                tot[i] += w * (p1[i] - p2[i])
        # Leading two terms (x^n and x^{n-1}) must cancel to < 1e-45
        assert abs(tot[0]) < mp.mpf("1e-40") * abs(tot[2])
        assert abs(tot[1]) < mp.mpf("1e-40") * abs(tot[2])
        # All x^j coefficients (0 <= j <= n-2) must be strictly positive!
        for j in range(2, n + 1):
            assert tot[j] > 0, f"Trial {trial}: non-positive coeff at deg {n - j}: {tot[j]}"
    print("  [HP] 40 random strictly log-concave Generalized Majorization trials all > 0")


def main():
    check_counterexample_roots()
    check_phase_constants_hp()
    check_random_majorization_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()

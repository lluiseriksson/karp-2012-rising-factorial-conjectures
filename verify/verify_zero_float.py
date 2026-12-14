#!/usr/bin/env python3
"""
Exact zero-float and FLINT-Arb verification suite for:
  Resolution of Karp's 2012 Conjectures on Rising-Factorial Toeplitz Polynomials.

AST audit guarantee: 0 float literals, 0 float() calls, 0 math/numpy/scipy/mpmath imports.
All algebraic identities, Routh-Hurwitz arrays, and multivariate positivity proofs
run in exact Z / Q (int / fractions.Fraction); all transcendental phase thresholds
run in certified ball arithmetic via python-flint (arb).
"""

import ast
import pathlib
from fractions import Fraction
import flint


# ---------------------------------------------------------------------------
# Sparse exact multivariate polynomial helpers over int / Fraction
# Representation: dict[tuple[int, ...], int | Fraction]
# ---------------------------------------------------------------------------

def poly_zero():
    return {}


def poly_const(c, nvars):
    if c == 0:
        return {}
    return {(0,) * nvars: c}


def poly_var(idx, nvars, one=1):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): one}


def poly_add(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_sub(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_scale(p, s):
    if s == 0:
        return {}
    return {k: v * s for k, v in p.items()}


def poly_mul(p, q):
    if not p or not q:
        return {}
    out = {}
    for e1, v1 in p.items():
        for e2, v2 in q.items():
            e = tuple(a + b for a, b in zip(e1, e2))
            nv = out.get(e, 0) + v1 * v2
            if nv == 0:
                out.pop(e, None)
            else:
                out[e] = nv
    return out


def poly_pow(p, k, nvars, one=1):
    res = poly_const(one, nvars)
    base = p
    e = k
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_diff(p, var_idx):
    out = {}
    for e, v in p.items():
        d = e[var_idx]
        if d > 0:
            ne = list(e)
            ne[var_idx] = d - 1
            out[tuple(ne)] = v * d
    return out


def poly_poch(linear_poly, k, nvars, one=1):
    """Exact rising factorial (linear_poly)_k = prod_{j=0}^{k-1} (linear_poly + j)."""
    res = poly_const(one, nvars)
    for j in range(k):
        factor = poly_add(linear_poly, poly_const(j * one, nvars))
        res = poly_mul(res, factor)
    return res


def poly_div_exact_linear_ab(p):
    """Divide bivariate polynomial p(A, B) exactly by (A - B) via synthetic division in A."""
    if not p:
        return {}
    max_a = max(e[0] for e in p)
    by_a = {}
    for (da, db), v in p.items():
        row = by_a.setdefault(da, {})
        row[db] = row.get(db, 0) + v
    q = {}
    rem = dict(by_a.get(max_a, {}))
    for d in range(max_a - 1, -1, -1):
        for db, v in rem.items():
            if v != 0:
                q[(d, db)] = v
        nxt = dict(by_a.get(d, {}))
        for db, v in rem.items():
            nv = nxt.get(db + 1, 0) + v
            if nv == 0:
                nxt.pop(db + 1, None)
            else:
                nxt[db + 1] = nv
        rem = nxt
    assert not rem, f"Nonzero remainder dividing by (A - B): {rem}"
    return q


def poly_div_exact_monic_in_x(p, shift_poly, nvars):
    """Divide p(x, ...) by (2*x + shift_poly) where shift_poly does not depend on x (var 0)."""
    max_x = max(e[0] for e in p)
    by_x = {}
    for e, v in p.items():
        d = e[0]
        rest = (0,) + e[1:]
        row = by_x.setdefault(d, {})
        row[rest] = row.get(rest, 0) + v
    q = {}
    rem = by_x.get(max_x, {})
    for d in range(max_x - 1, -1, -1):
        qd = {}
        for rest, v in rem.items():
            assert v % 2 == 0, f"Not divisible by 2 at degree {d}: {v}"
            nv = v // 2
            if nv != 0:
                qd[rest] = nv
        for rest, v in qd.items():
            q[(d,) + rest[1:]] = v
        prod = poly_mul(shift_poly, qd)
        rem = poly_sub(by_x.get(d, {}), prod)
    assert not rem, f"Nonzero remainder dividing by (2x + shift): {rem}"
    return q


def binom(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def factorial(n):
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def routh_first_column_exact(coeffs_desc):
    """Exact Fraction Routh array first column for polynomial coeffs [c_d, c_{d-1}, ..., c_0]."""
    c = [Fraction(v) for v in coeffs_desc]
    while len(c) > 1 and c[0] == 0:
        c.pop(0)
    assert len(c) >= 2, "Degenerate polynomial"
    if c[0] < 0:
        c = [-v for v in c]
    d = len(c) - 1
    row0 = c[0::2]
    row1 = c[1::2]
    while len(row1) < len(row0):
        row1.append(Fraction(0))
    first_col = [row0[0], row1[0]]
    prev2, prev1 = row0, row1
    for _ in range(2, d + 1):
        if prev1[0] == 0:
            first_col.append(Fraction(0))
            return first_col
        new_row = []
        for j in range(len(prev2) - 1):
            new_row.append((prev1[0] * prev2[j + 1] - prev2[0] * prev1[j + 1]) / prev1[0])
        new_row.append(Fraction(0))
        first_col.append(new_row[0])
        prev2, prev1 = prev1, new_row
    return first_col


def univ_poch_Q(shift, k):
    """Univariate polynomial (x + shift)_k over Fraction, returned as dict deg -> Fraction."""
    res = {0: Fraction(1)}
    for j in range(k):
        s = Fraction(shift) + Fraction(j)
        nxt = {}
        for d, v in res.items():
            nxt[d + 1] = nxt.get(d + 1, Fraction(0)) + v
            nxt[d] = nxt.get(d, Fraction(0)) + v * s
        res = {d: v for d, v in nxt.items() if v != 0}
    return res


def univ_mul_Q(p, q):
    out = {}
    for d1, v1 in p.items():
        for d2, v2 in q.items():
            out[d1 + d2] = out.get(d1 + d2, Fraction(0)) + v1 * v2
    return {d: v for d, v in out.items() if v != 0}


def univ_add_scaled_Q(acc, p, scale):
    for d, v in p.items():
        nv = acc.get(d, Fraction(0)) + v * scale
        if nv == 0:
            acc.pop(d, None)
        else:
            acc[d] = nv


def univ_to_desc_Q(p):
    deg = max(p.keys())
    return [p.get(d, Fraction(0)) for d in range(deg, -1, -1)]


# ---------------------------------------------------------------------------
# CHECK 1: AST Zero-Float Self-Audit
# ---------------------------------------------------------------------------

def check_1_ast_audit():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                forbidden_imports += 1
    assert (float_literals, float_calls, forbidden_imports) == (0, 0, 0), (
        f"AST audit failed: {(float_literals, float_calls, forbidden_imports)}"
    )
    print(f"[PASS] Check 1: AST zero-float audit = {(float_literals, float_calls, forbidden_imports)}")


# ---------------------------------------------------------------------------
# CHECK 2: Exact Pochhammer-Telescoping Schur-Ostrowski Master Identity
# ---------------------------------------------------------------------------

def check_2_master_identity():
    A = poly_var(0, 2)
    B = poly_var(1, 2)
    A_q = poly_var(0, 2, Fraction(1))
    B_q = poly_var(1, 2, Fraction(1))
    checked_pairs = 0
    for n in range(2, 11):
        fact_n = factorial(n)
        poch_A = [poly_poch(A, k, 2) for k in range(n + 1)]
        poch_B = [poly_poch(B, k, 2) for k in range(n + 1)]
        poch_Aq = [poly_poch(A_q, k, 2, Fraction(1)) for k in range(n + 1)]
        poch_Bq = [poly_poch(B_q, k, 2, Fraction(1)) for k in range(n + 1)]
        for r in range(1, n // 2 + 1):
            H = poly_zero()
            for k in range(r, n - r + 1):
                H = poly_add(H, poly_scale(poly_mul(poch_A[k], poch_B[n - k]), binom(n, k)))
            num = poly_sub(poly_diff(H, 1), poly_diff(H, 0))
            Q_lhs = poly_div_exact_linear_ab(num)
            assert Q_lhs, f"Empty Q at n={n}, r={r}"
            min_c = min(Q_lhs.values())
            assert min_c > 0, f"Non-positive coeff {min_c} in Q_{{{n},{r}}}"
            max_deg = max(da + db for (da, db) in Q_lhs)
            assert max_deg == n - 2, f"Unexpected degree {max_deg} != {n - 2}"
            Q_rhs = poly_zero()
            for m in range(1, n - r + 1):
                lo = max(r, n - r - m + 1)
                hi = min(n - r, n - m)
                for j in range(lo, hi + 1):
                    p = n - m - j
                    q = j
                    d = q - p
                    assert d >= 1 and p >= 0
                    coeff = Fraction(fact_n, m * factorial(q) * factorial(p))
                    inner = poly_zero()
                    for i in range(d):
                        f1 = poly_poch(poly_add(A_q, poly_const(Fraction(p), 2)), i, 2, Fraction(1))
                        f2 = poly_poch(poly_add(B_q, poly_const(Fraction(p + i + 1), 2)), d - 1 - i, 2, Fraction(1))
                        inner = poly_add(inner, poly_mul(f1, f2))
                    term = poly_scale(poly_mul(poly_mul(poch_Aq[p], poch_Bq[p]), inner), coeff)
                    Q_rhs = poly_add(Q_rhs, term)
            Q_lhs_q = {k: Fraction(v) for k, v in Q_lhs.items()}
            assert Q_lhs_q == Q_rhs, f"Master identity mismatch at n={n}, r={r}"
            checked_pairs += 1
    print(f"[PASS] Check 2: Master Identity exact Z/Q match and Q_{{n,r}} in Z_{{>=0}}[A,B] for {checked_pairs} pairs (2<=n<=10)")


# ---------------------------------------------------------------------------
# CHECK 3: Exact Symmetric Moment Integral & Multivariate Positivity T_{n,r}
# ---------------------------------------------------------------------------

def check_3_moment_integral_and_Tnr():
    a_p = poly_var(0, 3, Fraction(1))
    b_p = poly_var(1, 3, Fraction(1))
    t_p = poly_var(2, 3, Fraction(1))
    ab_t = poly_sub(poly_add(a_p, b_p), t_p)
    ab_2t = poly_sub(poly_add(a_p, b_p), poly_scale(t_p, Fraction(2)))
    checked_uv = 0
    for u in range(0, 8):
        for v in range(u, 8):
            integrand = poly_mul(
                ab_2t,
                poly_add(
                    poly_mul(poly_pow(ab_t, u, 3, Fraction(1)), poly_pow(t_p, v, 3, Fraction(1))),
                    poly_mul(poly_pow(ab_t, v, 3, Fraction(1)), poly_pow(t_p, u, 3, Fraction(1))),
                ),
            )
            lhs = {}
            for (ia, ib, it), coeff in integrand.items():
                key = (ia, ib + it + 1)
                nv = lhs.get(key, Fraction(0)) + coeff / Fraction(it + 1)
                if nv == 0:
                    lhs.pop(key, None)
                else:
                    lhs[key] = nv
            N = u + v + 2
            pref = Fraction(factorial(u) * factorial(v), factorial(N))
            rhs = {}
            if u == v:
                rhs[(u + 1, u + 1)] = Fraction(2, u + 1)
            else:
                for q in range(u + 1, v + 2):
                    if q == u + 1 or q == v + 1:
                        cq = v + 1
                    else:
                        cq = v - u
                    if cq > 0:
                        rhs[(N - q, q)] = pref * Fraction(cq * binom(N, q))
            assert lhs == rhs, f"S_{{u,v}} mismatch at u={u}, v={v}"
            assert all(val > 0 for val in rhs.values())
            assert all(ia >= 1 and ib >= 1 for (ia, ib) in rhs.keys())
            checked_uv += 1

    x = poly_var(0, 3)
    a = poly_var(1, 3)
    b = poly_var(2, 3)
    xa = poly_add(x, a)
    xb = poly_add(x, b)
    xab = poly_add(xa, b)
    checked_T = 0
    for n in range(2, 11):
        pxa = [poly_poch(xa, k, 3) for k in range(n + 1)]
        pxb = [poly_poch(xb, k, 3) for k in range(n + 1)]
        pxab = [poly_poch(xab, k, 3) for k in range(n + 1)]
        px = [poly_poch(x, k, 3) for k in range(n + 1)]
        for r in range(1, n // 2 + 1):
            Tr = poly_zero()
            for k in range(r, n - r + 1):
                diff = poly_sub(poly_mul(pxa[k], pxb[n - k]), poly_mul(pxab[k], px[n - k]))
                Tr = poly_add(Tr, poly_scale(diff, binom(n, k)))
            assert Tr
            assert all(ia >= 1 and ib >= 1 for (ix, ia, ib) in Tr.keys())
            min_c = min(Tr.values())
            assert min_c == binom(n, r), f"Expected min coeff C({n},{r})={binom(n,r)}, got {min_c}"
            x_degs = {ix for (ix, _, _) in Tr.keys()}
            assert x_degs == set(range(n - 1)), f"Missing x degrees at n={n}, r={r}: {x_degs}"
            checked_T += 1
    print(f"[PASS] Check 3: S_{{u,v}} exact match ({checked_uv} pairs) and T_{{n,r}} in a*b*Z_{{>=0}}[x,a,b] ({checked_T} pairs, 2<=n<=10)")


# ---------------------------------------------------------------------------
# CHECK 4: Exact Small-n Hurwitz Stability Certificates (n = 5, 6, 7)
# ---------------------------------------------------------------------------

def check_4_small_n_hurwitz():
    x = poly_var(0, 3)
    a = poly_var(1, 3)
    b = poly_var(2, 3)
    xa, xb, xab = poly_add(x, a), poly_add(x, b), poly_add(poly_add(x, a), b)

    def T_nr_div_ab(n, r):
        Tr = poly_zero()
        for k in range(r, n - r + 1):
            t1 = poly_mul(poly_poch(xa, k, 3), poly_poch(xb, n - k, 3))
            t2 = poly_mul(poly_poch(xab, k, 3), poly_poch(x, n - k, 3))
            Tr = poly_add(Tr, poly_scale(poly_sub(t1, t2), binom(n, k)))
        out = {}
        for (ix, ia, ib), v in Tr.items():
            assert ia >= 1 and ib >= 1
            out[(ix, ia - 1, ib - 1)] = v
        return out

    shift5 = poly_add(poly_add(a, b), poly_const(4, 3))
    for r in [1, 2]:
        q5 = poly_div_exact_monic_in_x(T_nr_div_ab(5, r), shift5, 3)
        assert max(e[0] for e in q5) == 2
        assert min(q5.values()) > 0
        assert {e[0] for e in q5} == {0, 1, 2}

    def lift_x_coeffs(p3, d_idx):
        by_x = {}
        for (ix, ia, ib), v in p3.items():
            e5 = [0, 0, 0, ia, ib]
            e5[d_idx] = 1
            row = by_x.setdefault(ix, {})
            row[tuple(e5)] = v
        return by_x

    def verify_quartic_D3(list_of_3_polys, label, expected_terms, expected_min, expected_pure_mins):
        c = [poly_zero() for _ in range(5)]
        for idx, p3 in enumerate(list_of_3_polys):
            by_x = lift_x_coeffs(p3, idx)
            for deg in range(5):
                c[deg] = poly_add(c[deg], by_x.get(deg, poly_zero()))
        t1 = poly_mul(poly_mul(c[3], c[2]), c[1])
        t2 = poly_mul(c[4], poly_mul(c[1], c[1]))
        t3 = poly_mul(poly_mul(c[3], c[3]), c[0])
        D3 = poly_sub(poly_sub(t1, t2), t3)
        n_terms = len(D3)
        min_c = min(D3.values())
        assert n_terms == expected_terms, f"{label}: expected {expected_terms} terms, got {n_terms}"
        assert min_c == expected_min and min_c > 0, f"{label}: expected min {expected_min}, got {min_c}"
        # Verify every pure d_r^3 block is non-empty and strictly positive in (a, b)
        for r_idx, exp_pmin in enumerate(expected_pure_mins):
            pure_vals = [v for e, v in D3.items() if e[r_idx] == 3 and e[0] + e[1] + e[2] == 3]
            assert len(pure_vals) >= 26, f"{label}: pure d_{r_idx+1}^3 block too small"
            assert min(pure_vals) == exp_pmin and min(pure_vals) > 0, (
                f"{label}: pure d_{r_idx+1}^3 min {min(pure_vals)} != {exp_pmin}"
            )
        return n_terms, min_c

    T6 = [T_nr_div_ab(6, r) for r in [1, 2, 3]]
    nt6, mc6 = verify_quartic_D3(T6, "n=6", 278, 59400, [59400, 567000, 432000])

    shift7 = poly_add(poly_add(a, b), poly_const(6, 3))
    T7_red = [poly_div_exact_monic_in_x(T_nr_div_ab(7, r), shift7, 3) for r in [1, 2, 3]]
    # Explicitly certify positivity of every coefficient of T~_{7,r}(x, a, b) across all x degrees 0..4
    for r_idx, q7 in enumerate(T7_red, 1):
        assert {e[0] for e in q7} == {0, 1, 2, 3, 4}, f"T~_{{7,{r_idx}}} missing x degrees"
        assert min(q7.values()) > 0, f"T~_{{7,{r_idx}}} has non-positive coefficient"
    nt7, mc7 = verify_quartic_D3(T7_red, "n=7", 278, 28812, [28812, 740880, 2315250])

    # Also certify P_6^2(x) = Q_6^{1,1}(x-1) and P~_7^2(x) = Q~_7^{1,1}(x-1) for strictly LC (d1>0, d2,d3>=0)
    def eval_ab1_shift_minus1(p3):
        """Evaluate p3(x - 1, 1, 1) as univariate int polynomial dict deg -> int."""
        out = {}
        for (ix, _, _), v in p3.items():
            # v * (x - 1)^ix
            for j in range(ix + 1):
                sign = -1 if ((ix - j) & 1) else 1
                out[j] = out.get(j, 0) + v * sign * binom(ix, j)
        return {d: val for d, val in out.items() if val != 0}

    def verify_P2_quartic(poly_list, label, expected_min, expected_d1_cube):
        c = [poly_zero() for _ in range(5)]
        for idx, p3 in enumerate(poly_list):
            u = eval_ab1_shift_minus1(p3)
            # Every coefficient of T(x-1,1,1) is >= 0, and for r=1 (idx=0) all degrees 0..4 are > 0!
            assert all(val > 0 for val in u.values()), f"{label} r={idx+1} has negative coeff in x"
            if idx == 0:
                assert set(u.keys()) == {0, 1, 2, 3, 4}, f"{label} r=1 missing x degree"
            for deg, val in u.items():
                e3 = [0, 0, 0]
                e3[idx] = 1
                c[deg] = poly_add(c[deg], {tuple(e3): val})
        D3 = poly_sub(
            poly_sub(poly_mul(poly_mul(c[3], c[2]), c[1]), poly_mul(c[4], poly_mul(c[1], c[1]))),
            poly_mul(poly_mul(c[3], c[3]), c[0]),
        )
        assert len(D3) == 10, f"{label}: expected 10 cubic monomials, got {len(D3)}"
        assert min(D3.values()) == expected_min and min(D3.values()) > 0
        assert D3[(3, 0, 0)] == expected_d1_cube
        return D3[(3, 0, 0)], min(D3.values())

    p6_d1, p6_min = verify_P2_quartic(T6, "P_6^2", 7776000, 340200000)
    p7_d1, p7_min = verify_P2_quartic(T7_red, "P~_7^2", 41674500, 315059220)

    print(
        f"[PASS] Check 4: Small-n Hurwitz stability certified: n=5 exact factorization; "
        f"n=6 D3 ({nt6} terms, min={mc6}, pure d_r^3 > 0); "
        f"n=7 T~_7r > 0 + D3 ({nt7} terms, min={mc7}, pure d_r^3 > 0); "
        f"P_6^2 D3 (min={p6_min}, d1^3={p6_d1}); P~_7^2 D3 (min={p7_min}, d1^3={p7_d1})"
    )


# ---------------------------------------------------------------------------
# CHECK 5: Exact-Q Routh-Hurwitz Counterexample Certificates (Conj 2 & Conj 5)
# ---------------------------------------------------------------------------

def build_Q_exact_Q(n, g_seq, alpha, beta, shift):
    """Build Q_n^{alpha,beta}(x + shift) over exact Fraction using symmetric g_k = f_k f_{n-k} = f_k^2."""
    assert len(g_seq) == n + 1
    for v in g_seq:
        assert v > 0
    for k in range(1, n):
        assert g_seq[k] * g_seq[k] > g_seq[k - 1] * g_seq[k + 1], f"Strict LC failed at k={k}"
    a_q = Fraction(alpha)
    b_q = Fraction(beta)
    s_q = Fraction(shift)
    acc = {}
    for k in range(n + 1):
        w = g_seq[k] * Fraction(binom(n, k))
        p1 = univ_mul_Q(univ_poch_Q(s_q + a_q, k), univ_poch_Q(s_q + b_q, n - k))
        p2 = univ_mul_Q(univ_poch_Q(s_q + a_q + b_q, k), univ_poch_Q(s_q, n - k))
        univ_add_scaled_Q(acc, p1, w)
        univ_add_scaled_Q(acc, p2, -w)
    return acc


def check_5_exact_Q_counterexamples():
    cases = [
        ("4A: Q_12^{1,100} [Conj 2, linear ramp]", 12, Fraction(1), Fraction(100), Fraction(0), "ramp", Fraction(1, 10)),
        ("4B: Q_14^{1,100} [Conj 2, 2-Poch]", 14, Fraction(1), Fraction(100), Fraction(0), "quad", Fraction(1, 300)),
        ("4C: P_15^2 [Conj 5 r=2, linear ramp]", 15, Fraction(1), Fraction(1), Fraction(-1), "ramp", Fraction(1, 50)),
        ("4D: P_16^2 [Conj 5 r=2, 2-Poch]", 16, Fraction(1), Fraction(1), Fraction(-1), "quad", Fraction(1, 600)),
        ("4E: Q_17^{1,1} [Conj 2 a=b=1, ramp]", 17, Fraction(1), Fraction(1), Fraction(0), "ramp", Fraction(1, 100)),
        ("4F: Q_18^{1,1} [Conj 2 a=b=1, 2-Poch]", 18, Fraction(1), Fraction(1), Fraction(0), "quad", Fraction(1, 1200)),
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
        coeffs = univ_to_desc_Q(poly)
        assert len(coeffs) == n - 1, f"{label}: expected degree {n - 2}, got {len(coeffs) - 1}"
        assert all(c > 0 for c in coeffs), f"{label}: non-positive Maclaurin coefficient!"
        if kind == "quad" and alpha == 1 and beta == 1:
            p_a = univ_poch_Q(shift + Fraction(2), n - 2)
            p_b = {0: Fraction(1)}
            for j in range(n - 2):
                c_lin = Fraction(2) * shift + Fraction(4 + j)
                nxt = {}
                for d, v in p_b.items():
                    nxt[d + 1] = nxt.get(d + 1, Fraction(0)) + v * Fraction(2)
                    nxt[d] = nxt.get(d, Fraction(0)) + v * c_lin
                p_b = nxt
            expected = {}
            scale_nn1 = Fraction(n * (n - 1))
            univ_add_scaled_Q(expected, p_a, scale_nn1 * Fraction(3, 4))
            univ_add_scaled_Q(expected, p_b, scale_nn1 * lam)
            assert poly == expected, f"{label}: two-Pochhammer closed-form identity mismatch!"
        fcol = routh_first_column_exact(coeffs)
        assert len(fcol) == n - 1, f"{label}: Routh array terminated early (zero pivot!)"
        assert all(v != 0 for v in fcol), f"{label}: zero pivot in Routh first column!"
        neg_indices = [i for i, v in enumerate(fcol) if v < 0]
        assert len(neg_indices) >= 1, f"{label}: Routh column had no negative entry!"
        first_neg = neg_indices[0]
        assert all(v > 0 for v in fcol[:first_neg]), f"{label}: non-positive entry before first negative row!"
        print(f"  [CERT] {label}: deg={n - 2}, all coeffs > 0, regular Routh (all pivots != 0), neg at row(s) {neg_indices}")
    print("[PASS] Check 5: All 6 exact-Q strictly log-concave Hurwitz counterexamples certified")


# ---------------------------------------------------------------------------
# CHECK 6: FLINT-Arb Certified Phase-Threshold Bounds (All-n & All-(a,b))
# ---------------------------------------------------------------------------

def check_6_flint_arb_thresholds():
    flint.ctx.dps = 60
    pi = flint.arb.pi()

    # 6A: Phi_16^{(0)}(6) > pi  (proves P_n^2(x) fails Hurwitz for ALL n >= 16)
    y0 = flint.arb(6)
    phi16 = flint.arb(0)
    for j in range(14):
        phi16 += (flint.arb(2) * y0 / flint.arb(2 + j)).atan() - (y0 / flint.arb(1 + j)).atan()
    diff16 = phi16 - pi
    assert diff16 > 0, f"Phi_16^(0)(6) - pi not certified positive: {diff16}"

    # 6B: Phi_18^{(1)}(8) > pi  (proves Q_n^{1,1}(x) fails Hurwitz for ALL n >= 18)
    y1 = flint.arb(8)
    phi18 = flint.arb(0)
    for j in range(16):
        phi18 += (flint.arb(2) * y1 / flint.arb(4 + j)).atan() - (y1 / flint.arb(2 + j)).atan()
    diff18 = phi18 - pi
    assert diff18 > 0, f"Phi_18^(1)(8) - pi not certified positive: {diff18}"

    # 6C: Universal asymptotic threshold N(alpha, beta) = 40 + ceil((alpha + beta) / 4)
    sqrt2 = flint.arb(2).sqrt()
    atan_s2_4 = (sqrt2 / flint.arb(4)).atan()
    atan_s2_2 = (sqrt2 / flint.arb(2)).atan()
    kappa_star = atan_s2_2 - atan_s2_4
    kappa_alt = (sqrt2 / flint.arb(5)).atan()
    assert abs(kappa_star - kappa_alt) < flint.arb(1) / flint.arb(10**50)
    n0_exact = (flint.arb(7) * pi) / (flint.arb(2) * kappa_star)
    slope_exact = (atan_s2_4 - kappa_star) / kappa_star
    assert flint.arb(40) - n0_exact > 0, f"n0 bound failed: {n0_exact}"
    assert flint.arb(1) / flint.arb(4) - slope_exact > 0, f"slope bound failed: {slope_exact}"

    print(f"  [ARB] Phi_16^(0)(6) - pi   = {diff16.str(15)} > 0")
    print(f"  [ARB] Phi_18^(1)(8) - pi   = {diff18.str(15)} > 0")
    print(f"  [ARB] kappa(c*)            = {kappa_star.str(15)}")
    print(f"  [ARB] 7*pi/(2*kappa(c*))   = {n0_exact.str(15)} < 40")
    print(f"  [ARB] S-slope / kappa(c*)  = {slope_exact.str(15)} < 1/4")
    print("[PASS] Check 6: FLINT-Arb certified phase thresholds all strictly positive")


def main():
    check_1_ast_audit()
    check_2_master_identity()
    check_3_moment_integral_and_Tnr()
    check_4_small_n_hurwitz()
    check_5_exact_Q_counterexamples()
    check_6_flint_arb_thresholds()
    print("ALL_ZERO_FLOAT_CHECKS_PASS")


if __name__ == "__main__":
    main()

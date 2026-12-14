"""
Pytest verification suite with adversarial negative controls for:
  Resolution of Karp's 2012 Conjectures on Rising-Factorial Toeplitz Polynomials.
"""

from fractions import Fraction
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check  # noqa: E402


def test_zero_float_suite():
    vzf.check_1_ast_audit()
    vzf.check_2_master_identity()
    vzf.check_3_moment_integral_and_Tnr()
    vzf.check_4_small_n_hurwitz()
    vzf.check_5_exact_Q_counterexamples()
    vzf.check_6_flint_arb_thresholds()


def test_hp_suite():
    hp_check.check_counterexample_roots()
    hp_check.check_phase_constants_hp()
    hp_check.check_random_majorization_hp()


def test_negative_control_non_log_concave_fails_positivity():
    """Adversarial control: a non-log-concave (convex) sequence produces negative Maclaurin coeffs."""
    # f = (10, 1, 1, 10) for n=3 violates f_1^2 >= f_0 f_2; f_1 f_2 - f_0 f_3 = 1 - 100 = -99 < 0
    f = [Fraction(10), Fraction(1), Fraction(1), Fraction(10)]
    n = 3
    a_q, b_q = Fraction(1), Fraction(1)
    acc = {}
    for k in range(n + 1):
        w = f[k] * f[n - k] * Fraction(vzf.binom(n, k))
        p1 = vzf.univ_mul_Q(vzf.univ_poch_Q(a_q, k), vzf.univ_poch_Q(b_q, n - k))
        p2 = vzf.univ_mul_Q(vzf.univ_poch_Q(a_q + b_q, k), vzf.univ_poch_Q(Fraction(0), n - k))
        vzf.univ_add_scaled_Q(acc, p1, w)
        vzf.univ_add_scaled_Q(acc, p2, -w)
    coeffs = vzf.univ_to_desc_Q(acc)
    assert all(c < 0 for c in coeffs), "Expected negative coefficients for log-convex sequence"


def test_negative_control_geometric_sequence_vanishes_identically():
    """Adversarial control: geometric sequence f_k = 3^k yields Q_n^{a,b}(x) == 0 identically."""
    n = 6
    f = [Fraction(3**k) for k in range(n + 1)]
    a_q, b_q = Fraction(2, 3), Fraction(5, 2)
    acc = {}
    for k in range(n + 1):
        w = f[k] * f[n - k] * Fraction(vzf.binom(n, k))
        p1 = vzf.univ_mul_Q(vzf.univ_poch_Q(a_q, k), vzf.univ_poch_Q(b_q, n - k))
        p2 = vzf.univ_mul_Q(vzf.univ_poch_Q(a_q + b_q, k), vzf.univ_poch_Q(Fraction(0), n - k))
        vzf.univ_add_scaled_Q(acc, p1, w)
        vzf.univ_add_scaled_Q(acc, p2, -w)
    assert acc == {}, f"Expected identically zero polynomial for geometric f_k, got {acc}"


def test_negative_control_pf_inf_binomial_is_hurwitz_stable():
    """Positive contrast control: PF_inf binomial sequence f_k = C(n,k) is Hurwitz stable at n=16, 18."""
    for n, shift in [(16, Fraction(-1)), (18, Fraction(0))]:
        g = [Fraction(vzf.binom(n, k) ** 2) for k in range(n + 1)]
        poly = vzf.build_Q_exact_Q(n, g, Fraction(1), Fraction(1), shift)
        fcol = vzf.routh_first_column_exact(vzf.univ_to_desc_Q(poly))
        assert all(v > 0 for v in fcol), f"Expected Hurwitz stability for PF_inf C({n},k)"


def test_negative_control_routh_detector_known_polynomials():
    """Adversarial control: Routh-Hurwitz detector distinguishes known stable vs unstable cubics."""
    # Unstable: x^3 + x^2 + x + 2 has c2*c1 - c3*c0 = 1 - 2 = -1 < 0
    fcol_bad = vzf.routh_first_column_exact([Fraction(1), Fraction(1), Fraction(1), Fraction(2)])
    assert any(v < 0 for v in fcol_bad)
    # Stable: (x+1)^4 = x^4 + 4x^3 + 6x^2 + 4x + 1
    fcol_good = vzf.routh_first_column_exact([Fraction(1), Fraction(4), Fraction(6), Fraction(4), Fraction(1)])
    assert all(v > 0 for v in fcol_good)


def test_odd_n_universal_root():
    """Verify exact universal root x = -(a + b + n - 1)/2 for odd n = 3, 5, 7, 9."""
    for n in [3, 5, 7, 9]:
        a_q, b_q = Fraction(2, 5), Fraction(7, 3)
        x0 = -(a_q + b_q + Fraction(n - 1)) / Fraction(2)
        g = [Fraction(1) + Fraction(k * (n - k), 7) for k in range(n + 1)]
        poly = vzf.build_Q_exact_Q(n, g, a_q, b_q, Fraction(0))
        val = sum(c * (x0 ** d) for d, c in poly.items())
        assert val == 0, f"Expected exact root at x0={x0} for odd n={n}, got {val}"

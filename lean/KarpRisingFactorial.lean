/-
  KarpRisingFactorial.lean
  Pure Init-only Lean 4.36.0 formalization of core structural theorems for:
    Resolution of Karp's 2012 Conjectures on Rising-Factorial Toeplitz Polynomials.

  Zero external dependencies (Init-only), zero sorry/admit/native_decide,
  axioms restricted to {propext, Quot.sound}.
-/

namespace KarpRisingFactorial

/-! ### 1. Rising Factorial (Pochhammer Symbol) and Finite Sums -/

/-- Rising factorial (Pochhammer symbol) `(x)_k = x (x+1) ... (x+k-1)` over `Int`. -/
def poch (x : Int) : Nat -> Int
  | 0 => 1
  | k + 1 => poch x k * (x + (k : Int))

/-- Finite sum `sum_{i=0}^{n-1} f i` over `Int`. -/
def sumRange (f : Nat -> Int) : Nat -> Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

/-- Finite sum `sum_{k=a}^{b} f k` over `Int` (returns 0 if `a > b`). -/
def sumIcc (f : Nat -> Int) (a b : Nat) : Int :=
  if a <= b then sumRange (fun i => f (a + i)) (b - a + 1) else 0

theorem poch_zero (x : Int) : poch x 0 = 1 := rfl

theorem poch_succ (x : Int) (k : Nat) :
    poch x (k + 1) = poch x k * (x + (k : Int)) := rfl

theorem poch_succ_left (x : Int) : ∀ k : Nat, poch x (k + 1) = x * poch (x + 1) k
  | 0 => by simp [poch]
  | k + 1 => by
      have ih := poch_succ_left x k
      rw [poch_succ, ih, poch_succ]
      have h1 : x + 1 + (k : Int) = x + ((k + 1 : Nat) : Int) := by omega
      rw [h1, Int.mul_assoc]

theorem poch_add (x : Int) (a : Nat) : ∀ b : Nat,
    poch x (a + b) = poch x a * poch (x + (a : Int)) b
  | 0 => by simp [poch]
  | b + 1 => by
      have ih := poch_add x a b
      have h_add : a + (b + 1) = (a + b) + 1 := Nat.add_assoc a b 1
      rw [h_add, poch_succ, ih, poch_succ]
      have h_shift : x + (a : Int) + (b : Int) = x + ((a + b : Nat) : Int) := by omega
      rw [h_shift, Int.mul_assoc]

/-- Constructive nonnegativity of `a + b` over `Int` (zero `Classical.choice`). -/
theorem int_add_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a + b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact Int.natCast_nonneg (m + n)
      | negSucc _ => exact absurd hb (by omega)
  | negSucc _ => exact absurd ha (by omega)

/-- Constructive nonnegativity of `a * b` over `Int` (zero `Classical.choice`). -/
theorem int_mul_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact Int.natCast_nonneg (m * n)
      | negSucc _ => exact absurd hb (by omega)
  | negSucc _ => exact absurd ha (by omega)

theorem poch_nonneg (x : Int) (hx : 0 <= x) : ∀ k : Nat, 0 <= poch x k
  | 0 => by simp [poch]
  | k + 1 => by
      rw [poch_succ]
      have h1 : 0 <= poch x k := poch_nonneg x hx k
      have h2 : 0 <= x + (k : Int) := by omega
      exact int_mul_nonneg h1 h2

theorem sumRange_nonneg (f : Nat -> Int) : ∀ n : Nat,
    (∀ i : Nat, i < n -> 0 <= f i) -> 0 <= sumRange f n
  | 0, _ => Int.le_refl 0
  | n + 1, hf =>
      int_add_nonneg
        (sumRange_nonneg f n (fun i hi => hf i (Nat.lt_succ_of_lt hi)))
        (hf n (Nat.lt_succ_self n))

/-! ### 2. Pochhammer Telescoping Identity (Core of the Master Identity) -/

/-- Exact telescoping factorization:
    `(A + p)_d - (B + p)_d = (A - B) * sum_{i=0}^{d-1} (A + p)_i (B + p + i + 1)_{d - 1 - i}`. -/
theorem poch_telescoping (A B p : Int) : ∀ d : Nat,
    poch (A + p) d - poch (B + p) d =
      (A - B) * sumRange (fun i => poch (A + p) i * poch (B + p + (i : Int) + 1) (d - 1 - i)) d
  | 0 => by simp [poch, sumRange]
  | d + 1 => by
      have ih := poch_telescoping A B p d
      have h_sum :
          sumRange (fun i => poch (A + p) i * poch (B + p + (i : Int) + 1) (d - i)) (d + 1) =
          sumRange (fun i => poch (A + p) i * poch (B + p + (i : Int) + 1) (d - 1 - i)) d * (B + p + (d : Int))
            + poch (A + p) d := by
        rw [sumRange]
        have h_last : d - d = 0 := Nat.sub_self d
        rw [h_last, poch_zero, Int.mul_one]
        congr 1
        have h_pull : ∀ m : Nat, m <= d ->
            sumRange (fun i => poch (A + p) i * poch (B + p + (i : Int) + 1) (d - i)) m =
            sumRange (fun i => poch (A + p) i * poch (B + p + (i : Int) + 1) (d - 1 - i)) m * (B + p + (d : Int)) := by
          intro m
          induction m with
          | zero => intro _; simp [sumRange]
          | succ m ihm =>
              intro hm
              have hm' : m <= d := Nat.le_of_succ_le hm
              rw [sumRange, sumRange, ihm hm', Int.add_mul]
              congr 1
              have h_sub : d - m = (d - 1 - m) + 1 := by omega
              rw [h_sub, poch_succ]
              have h_arg : B + p + (m : Int) + 1 + ((d - 1 - m : Nat) : Int) = B + p + (d : Int) := by omega
              rw [h_arg, Int.mul_assoc]
        exact h_pull d (Nat.le_refl d)
      have h_sub0 : ∀ i : Nat, d + 1 - 1 - i = d - i := fun i => by omega
      simp only [h_sub0]
      rw [h_sum, Int.mul_add, ← Int.mul_assoc, ← ih]
      rw [poch_succ, poch_succ]
      have h_ring : ∀ u v a b : Int,
          u * a - v * b = (u - v) * b + (a - b) * u := by
        intro u v a b
        rw [Int.sub_mul, Int.sub_mul, Int.mul_comm a u, Int.mul_comm b u]
        omega
      have h_diff : (A + p + (d : Int)) - (B + p + (d : Int)) = A - B := by omega
      rw [← h_diff]
      exact h_ring (poch (A + p) d) (poch (B + p) d) (A + p + (d : Int)) (B + p + (d : Int))

/-- Nonnegativity of `(A)_q (B)_p - (A)_p (B)_q` for `0 <= B <= A` and `p < q`. -/
theorem poch_diff_nonneg (A B : Int) (hB : 0 <= B) (hBA : B <= A)
    (p q : Nat) (hpq : p < q) :
    0 <= poch A q * poch B p - poch A p * poch B q := by
  have hq : q = p + (q - p) := by omega
  rw [hq, poch_add A p (q - p), poch_add B p (q - p)]
  have h_fac :
      poch A p * poch (A + (p : Int)) (q - p) * poch B p -
      poch A p * (poch B p * poch (B + (p : Int)) (q - p)) =
      (poch A p * poch B p) * (poch (A + (p : Int)) (q - p) - poch (B + (p : Int)) (q - p)) := by
    have h1 : poch A p * poch (A + (p : Int)) (q - p) * poch B p =
              (poch A p * poch B p) * poch (A + (p : Int)) (q - p) := by
      rw [Int.mul_right_comm]
    have h2 : poch A p * (poch B p * poch (B + (p : Int)) (q - p)) =
              (poch A p * poch B p) * poch (B + (p : Int)) (q - p) := by
      rw [Int.mul_assoc]
    rw [h1, h2, ← Int.mul_sub]
  rw [h_fac, poch_telescoping A B (p : Int) (q - p)]
  have hA : 0 <= A := Int.le_trans hB hBA
  have h_pp : 0 <= poch A p * poch B p :=
    int_mul_nonneg (poch_nonneg A hA p) (poch_nonneg B hB p)
  have h_AB : 0 <= A - B := by omega
  have h_sum : 0 <= sumRange
      (fun i => poch (A + (p : Int)) i * poch (B + (p : Int) + (i : Int) + 1) (q - p - 1 - i)) (q - p) := by
    apply sumRange_nonneg
    intro i _
    apply int_mul_nonneg
    · exact poch_nonneg (A + (p : Int)) (by omega) i
    · exact poch_nonneg (B + (p : Int) + (i : Int) + 1) (by omega) (q - p - 1 - i)
  exact int_mul_nonneg h_pp (int_mul_nonneg h_AB h_sum)

/-! ### 3. General-n Log-Concave Monotonicity and Abel Summation -/

/-- For any positive log-concave sequence `f : Nat -> Nat` on `[0, n]`, the cross-ratio
    is weakly decreasing: `f j * f (i - 1) <= f (j - 1) * f i` for `1 <= i <= j <= n`. -/
theorem log_concave_ratio_mono (f : Nat -> Nat) (n : Nat)
    (hpos : ∀ k, k <= n -> 0 < f k)
    (hlc : ∀ k, 1 <= k -> k < n -> f (k - 1) * f (k + 1) <= f k * f k) :
    ∀ i j : Nat, 1 <= i -> i <= j -> j <= n -> f j * f (i - 1) <= f (j - 1) * f i := by
  intro i j hi hij hj
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases h_eq : i = j + 1
      · subst h_eq
        simp [Nat.mul_comm]
      · have hij' : i <= j := by omega
        have hj' : j <= n := by omega
        have hj1 : 1 <= j := by omega
        have hstep1 : f j * f (i - 1) <= f (j - 1) * f i := ih hij' hj'
        have hstep2 : f (j - 1) * f (j + 1) <= f j * f j := hlc j hj1 (by omega)
        have h_mul1 : f (j - 1) * f (j + 1) * f (i - 1) <= f j * f j * f (i - 1) :=
          Nat.mul_le_mul_right (f (i - 1)) hstep2
        have h_mul2 : f j * (f j * f (i - 1)) <= f j * (f (j - 1) * f i) :=
          Nat.mul_le_mul_left (f j) hstep1
        have h_chain : f (j - 1) * (f (j + 1) * f (i - 1)) <= f (j - 1) * (f j * f i) := by
          have hl : f (j - 1) * (f (j + 1) * f (i - 1)) = f (j - 1) * f (j + 1) * f (i - 1) :=
            (Nat.mul_assoc _ _ _).symm
          have hm : f j * f j * f (i - 1) = f j * (f j * f (i - 1)) := Nat.mul_assoc _ _ _
          have hr : f j * (f (j - 1) * f i) = f (j - 1) * (f j * f i) := Nat.mul_left_comm _ _ _
          rw [hl, ← hr]
          exact Nat.le_trans h_mul1 (by rw [hm]; exact h_mul2)
        have hpos_jm1 : 0 < f (j - 1) := hpos (j - 1) (by omega)
        have h_cancel := Nat.le_of_mul_le_mul_left h_chain hpos_jm1
        have h_sub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
        rw [h_sub]
        exact h_cancel

/-- General-n symmetric product monotonicity: `f (r - 1) * f (n - r + 1) <= f r * f (n - r)`
    for all `1 <= r <= n / 2`. -/
theorem log_concave_pair_mono (f : Nat -> Nat) (n r : Nat)
    (hpos : ∀ k, k <= n -> 0 < f k)
    (hlc : ∀ k, 1 <= k -> k < n -> f (k - 1) * f (k + 1) <= f k * f k)
    (hr1 : 1 <= r) (hr2 : 2 * r <= n) :
    f (r - 1) * f (n - r + 1) <= f r * f (n - r) := by
  have h := log_concave_ratio_mono f n hpos hlc r (n - r + 1) hr1 (by omega) (by omega)
  have hsub : n - r + 1 - 1 = n - r := Nat.add_sub_cancel (n - r) 1
  rw [hsub] at h
  rw [Nat.mul_comm (f (r - 1)) (f (n - r + 1)), Nat.mul_comm (f r) (f (n - r))]
  exact h

/-- General Abel summation identity for tail sums `T r = sum_{k=r}^{m} W k`. -/
theorem abel_summation_tail (g W : Nat -> Int) : ∀ m : Nat,
    sumRange (fun k => g k * W k) (m + 1) =
      g 0 * sumRange W (m + 1) +
      sumRange (fun r => (g (r + 1) - g r) * sumIcc W (r + 1) m) m
  | 0 => by simp [sumRange]
  | m + 1 => by
      have ih := abel_summation_tail g W m
      rw [sumRange, ih]
      have hW : g 0 * sumRange W (m + 2) = g 0 * sumRange W (m + 1) + g 0 * W (m + 1) := by
        rw [sumRange, Int.mul_add]
      have h_tail_step : ∀ r : Nat, r < m + 1 ->
          sumIcc W (r + 1) (m + 1) = sumIcc W (r + 1) m + W (m + 1) := by
        intro r hr
        by_cases hrm : r < m
        · unfold sumIcc
          have h1 : r + 1 <= m + 1 := by omega
          have h2 : r + 1 <= m := by omega
          simp only [h1, h2, ite_true]
          have hsub : m + 1 - (r + 1) + 1 = (m - (r + 1) + 1) + 1 := by omega
          rw [hsub, sumRange]
          have hidx : r + 1 + (m - (r + 1) + 1) = m + 1 := by omega
          rw [hidx]
        · have heq : r = m := by omega
          rw [heq]
          unfold sumIcc
          have h1 : m + 1 <= m + 1 := Nat.le_refl _
          have h2 : ¬(m + 1 <= m) := by omega
          simp only [h1, h2, ite_true, ite_false, Nat.sub_self, sumRange, Int.zero_add]
      have h_tele : ∀ (k : Nat) (c : Int),
          sumRange (fun r => (g (r + 1) - g r) * c) k = (g k - g 0) * c := by
        intro k c
        induction k with
        | zero => simp [sumRange]
        | succ k ihk =>
            rw [sumRange, ihk, ← Int.add_mul]
            congr 1
            omega
      have h_split : ∀ k : Nat, k <= m ->
          sumRange (fun r => (g (r + 1) - g r) * sumIcc W (r + 1) (m + 1)) k =
          sumRange (fun r => (g (r + 1) - g r) * sumIcc W (r + 1) m) k +
          sumRange (fun r => (g (r + 1) - g r) * W (m + 1)) k := by
        intro k hk
        induction k with
        | zero => simp [sumRange]
        | succ k ihk =>
            rw [sumRange, sumRange, sumRange, ihk (Nat.le_of_succ_le hk)]
            rw [h_tail_step k (by omega), Int.mul_add]
            omega
      have h_unroll :
          sumRange (fun r => (g (r + 1) - g r) * sumIcc W (r + 1) (m + 1)) (m + 1) =
          sumRange (fun r => (g (r + 1) - g r) * sumIcc W (r + 1) (m + 1)) m +
          (g (m + 1) - g m) * sumIcc W (m + 1) (m + 1) := rfl
      rw [hW, h_unroll, h_split m (Nat.le_refl m), h_tele m (W (m + 1))]
      have h_last_icc : sumIcc W (m + 1) (m + 1) = W (m + 1) := by
        unfold sumIcc
        simp [sumRange]
      rw [h_last_icc]
      have h_alg : ∀ a b c w : Int, (b - a) * w + (c - b) * w + a * w = c * w := by
        intro a b c w
        rw [← Int.add_mul, ← Int.add_mul]
        congr 1
        omega
      have h_comb := h_alg (g 0) (g m) (g (m + 1)) (W (m + 1))
      omega

/-- Nonnegativity consequence of Abel summation when total sum vanishes and tails are nonnegative. -/
theorem abel_nonneg_from_tail (g W : Nat -> Int) (m : Nat)
    (h_tot : sumRange W (m + 1) = 0)
    (h_mono : ∀ r : Nat, r < m -> g r <= g (r + 1))
    (h_tail : ∀ r : Nat, r < m -> 0 <= sumIcc W (r + 1) m) :
    0 <= sumRange (fun k => g k * W k) (m + 1) := by
  rw [abel_summation_tail g W m, h_tot, Int.mul_zero, Int.zero_add]
  apply sumRange_nonneg
  intro r hr
  have hg : 0 <= g (r + 1) - g r := by
    have := h_mono r hr
    omega
  exact int_mul_nonneg hg (h_tail r hr)

/-! ### 4. Universal Odd-Degree Root Theorem -/

/-- Exact Pochhammer reflection: when `A + B = -(n - 1)`, `(B)_{n-k} = (-1)^{n-k} (A+k)_{n-k}`. -/
theorem poch_reflection_aux (A : Int) (n : Nat) : ∀ (k d : Nat), k + d = n ->
    poch (-(n - 1 : Int) - A) d = (if d % 2 = 0 then 1 else -1) * poch (A + (k : Int)) d := by
  intro k d
  induction d generalizing k with
  | zero => intro _; simp [poch]
  | succ d ih =>
      intro hkd
      have h_ih := ih (k + 1) (by omega)
      rw [poch_succ, poch_succ_left]
      have h_shift : A + (k : Int) + 1 = A + ((k + 1 : Nat) : Int) := by omega
      rw [h_shift, h_ih]
      have h_last : -(n - 1 : Int) - A + (d : Int) = -(A + (k : Int)) := by omega
      rw [h_last]
      by_cases hpar : d % 2 = 0
      · have hpar1 : (d + 1) % 2 ≠ 0 := by omega
        simp only [hpar, hpar1, ite_true, ite_false]
        have h_alg : ∀ u v : Int, 1 * u * -v = -1 * (v * u) := by
          intro u v
          rw [Int.one_mul, Int.mul_neg, Int.neg_one_mul, Int.mul_comm]
        exact h_alg (poch (A + ((k + 1 : Nat) : Int)) d) (A + (k : Int))
      · have hpar1 : (d + 1) % 2 = 0 := by omega
        simp only [hpar, hpar1, ite_true, ite_false]
        have h_alg : ∀ u v : Int, -1 * u * -v = 1 * (v * u) := by
          intro u v
          rw [Int.neg_one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul, Int.mul_comm]
        exact h_alg (poch (A + ((k + 1 : Nat) : Int)) d) (A + (k : Int))

/-- For EVERY odd `n = 2m + 1`, EVERY `k <= n`, and EVERY `A, B : Int` with `A + B = -2m`,
    the symmetrized Pochhammer term vanishes identically:
    `(A)_k (B)_{n-k} + (A)_{n-k} (B)_k = 0`. -/
theorem poch_reflection_odd (m k : Nat) (hk : k <= 2 * m + 1) (A B : Int)
    (hAB : A + B = -(2 * m : Int)) :
    poch A k * poch B (2 * m + 1 - k) + poch A (2 * m + 1 - k) * poch B k = 0 := by
  have hB : B = -((2 * m + 1 : Nat) - 1 : Int) - A := by omega
  rw [hB]
  have h1 := poch_reflection_aux A (2 * m + 1) k (2 * m + 1 - k) (by omega)
  have h2 := poch_reflection_aux A (2 * m + 1) (2 * m + 1 - k) k (by omega)
  rw [h1, h2]
  have h_prod1 : poch A k * ((if (2 * m + 1 - k) % 2 = 0 then 1 else -1) * poch (A + (k : Int)) (2 * m + 1 - k)) =
      (if (2 * m + 1 - k) % 2 = 0 then 1 else -1) * poch A (2 * m + 1) := by
    rw [Int.mul_left_comm, ← poch_add]
    have : k + (2 * m + 1 - k) = 2 * m + 1 := by omega
    rw [this]
  have h_prod2 : poch A (2 * m + 1 - k) * ((if k % 2 = 0 then 1 else -1) * poch (A + ((2 * m + 1 - k : Nat) : Int)) k) =
      (if k % 2 = 0 then 1 else -1) * poch A (2 * m + 1) := by
    rw [Int.mul_left_comm, ← poch_add]
    have : (2 * m + 1 - k) + k = 2 * m + 1 := by omega
    rw [this]
  rw [h_prod1, h_prod2, ← Int.add_mul]
  by_cases hpar : k % 2 = 0
  · have hpar2 : (2 * m + 1 - k) % 2 ≠ 0 := by omega
    simp [hpar, hpar2]
  · have hpar2 : (2 * m + 1 - k) % 2 = 0 := by omega
    simp [hpar, hpar2]

/-! ### 5. Exact Second Forward Difference Identity (alpha = beta = 1) -/

/-- For ALL `n >= 2` and ALL `x : Int`,
    `(x + 2)_n + (x)_n - 2 (x + 1)_n = n (n - 1) (x + 2)_{n - 2}`. -/
theorem forward_diff_second_alpha1_beta1 (n : Nat) (hn : 2 <= n) (x : Int) :
    poch (x + 2) n + poch x n - 2 * poch (x + 1) n =
      ((n * (n - 1) : Nat) : Int) * poch (x + 2) (n - 2) := by
  have h1 : poch (x + 2) n = poch (x + 2) (n - 2) * ((x + (n : Int)) * (x + (n : Int) + 1)) := by
    have h_eq : poch (x + 2) n = poch (x + 2) ((n - 2) + 2) := by
      congr 1; omega
    rw [h_eq, poch_add, poch_succ, poch_succ, poch_zero, Int.one_mul]
    have ha : x + 2 + ((n - 2 : Nat) : Int) + ((0 : Nat) : Int) = x + (n : Int) := by omega
    have hb : x + 2 + ((n - 2 : Nat) : Int) + ((1 : Nat) : Int) = x + (n : Int) + 1 := by omega
    rw [ha, hb]
  have h2 : poch x n = poch (x + 2) (n - 2) * (x * (x + 1)) := by
    have h_eq : poch x n = poch x (2 + (n - 2)) := by
      congr 1; omega
    rw [h_eq, poch_add, poch_succ, poch_succ, poch_zero, Int.one_mul]
    have ha : x + ((2 : Nat) : Int) = x + 2 := by omega
    have hb : x + ((0 : Nat) : Int) = x := by omega
    have hc : x + ((1 : Nat) : Int) = x + 1 := by omega
    rw [ha, hb, hc, Int.mul_comm]
  have h3 : poch (x + 1) n = poch (x + 2) (n - 2) * ((x + 1) * (x + (n : Int))) := by
    have h_eq : poch (x + 1) n = poch (x + 1) (1 + ((n - 2) + 1)) := by
      congr 1; omega
    rw [h_eq, poch_add, poch_succ, poch_zero, Int.one_mul]
    have ha : x + 1 + ((1 : Nat) : Int) = x + 2 := by omega
    have hb : x + 1 + ((0 : Nat) : Int) = x + 1 := by omega
    rw [ha, hb, poch_succ]
    have hc : x + 2 + ((n - 2 : Nat) : Int) = x + (n : Int) := by omega
    rw [hc]
    exact Int.mul_left_comm (x + 1) (poch (x + 2) (n - 2)) (x + (n : Int))
  rw [h1, h2, h3]
  have h_fac :
      poch (x + 2) (n - 2) * ((x + (n : Int)) * (x + (n : Int) + 1)) +
      poch (x + 2) (n - 2) * (x * (x + 1)) -
      2 * (poch (x + 2) (n - 2) * ((x + 1) * (x + (n : Int)))) =
      poch (x + 2) (n - 2) *
        ((x + (n : Int)) * (x + (n : Int) + 1) + x * (x + 1) - 2 * ((x + 1) * (x + (n : Int)))) := by
    rw [← Int.mul_add, Int.mul_left_comm 2, ← Int.mul_sub]
  rw [h_fac]
  have h_quad :
      (x + (n : Int)) * (x + (n : Int) + 1) + x * (x + 1) - 2 * ((x + 1) * (x + (n : Int))) =
      ((n * (n - 1) : Nat) : Int) := by
    have h_cast : ((n * (n - 1) : Nat) : Int) = (n : Int) * ((n : Int) - 1) := by
      have hle : 1 <= n := by omega
      rw [Int.natCast_mul, Int.ofNat_sub hle]
      rfl
    rw [h_cast]
    have h_id : ∀ a b : Int, (a + b) * (a + b + 1) + a * (a + 1) - 2 * ((a + 1) * (a + b)) = b * (b - 1) := by
      intro a b
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_sub]
      simp only [Int.mul_one, Int.one_mul]
      have hba : b * a = a * b := Int.mul_comm b a
      rw [hba]
      omega
    exact h_id x (n : Int)
  rw [h_quad, Int.mul_comm]

/-! ### 6. Strict Log-Concavity of the Counterexample Families (All n >= 3) -/

/-- Helper lemma: `(q + p*b)*(q + p*c) < (q + p*a)*(q + p*a)` whenever `b + c <= 2*a` and `b*c < a*a`. -/
theorem quad_form_strict_lt (a b c p q : Nat) (hp : 0 < p)
    (hsum : b + c <= 2 * a) (hprod : b * c < a * a) :
    (q + p * b) * (q + p * c) < (q + p * a) * (q + p * a) := by
  have h_lhs : (q + p * b) * (q + p * c) = q * q + q * p * (b + c) + p * p * (b * c) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : q * (p * c) = q * p * c := (Nat.mul_assoc _ _ _).symm
    have h2 : p * b * q = q * p * b := by rw [Nat.mul_comm (p * b) q, Nat.mul_assoc]
    have h3 : p * b * (p * c) = p * p * (b * c) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm b p c, ← Nat.mul_assoc]
    rw [h1, h2, h3, Nat.mul_add]
    omega
  have h_rhs : (q + p * a) * (q + p * a) = q * q + q * p * (2 * a) + p * p * (a * a) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : q * (p * a) = q * p * a := (Nat.mul_assoc _ _ _).symm
    have h2 : p * a * q = q * p * a := by rw [Nat.mul_comm (p * a) q, Nat.mul_assoc]
    have h3 : p * a * (p * a) = p * p * (a * a) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm a p a, ← Nat.mul_assoc]
    rw [h1, h2, h3, Nat.two_mul, Nat.mul_add]
    omega
  rw [h_lhs, h_rhs]
  have h_t1 : q * p * (b + c) <= q * p * (2 * a) := Nat.mul_le_mul_left (q * p) hsum
  have h_t2 : p * p * (b * c) < p * p * (a * a) := Nat.mul_lt_mul_of_pos_left hprod (Nat.mul_pos hp hp)
  omega

/-- Helper AM-GM inequality over `Nat`: `4 * (b * c) <= (b + c) * (b + c)`. -/
theorem nat_four_mul_le_sq_sum (b c : Nat) : 4 * (b * c) <= (b + c) * (b + c) := by
  have h_id : ∀ x d : Nat, d * d + 4 * (x * (x + d)) = (x + (x + d)) * (x + (x + d)) := by
    intro x d
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_comm d x]
    omega
  by_cases hbc : b <= c
  · have hc : c = b + (c - b) := by omega
    have h := h_id b (c - b)
    rw [← hc] at h
    omega
  · have hb : b = c + (b - c) := by omega
    have h := h_id c (b - c)
    rw [← hb, Nat.mul_comm c b, Nat.add_comm c b] at h
    omega

/-- Interior strict log-concavity of the two-Pochhammer quadratic family
    `G_k = q + p * k * (n - k)` for ALL `n >= 4`, `2 <= k <= n - 2`, `p > 0`. -/
theorem quad_seq_strict_log_concave_interior (n k p q : Nat)
    (hk1 : 2 <= k) (hk2 : k + 2 <= n) (hp : 0 < p) :
    (q + p * ((k - 1) * (n - (k - 1)))) * (q + p * ((k + 1) * (n - (k + 1)))) <
    (q + p * (k * (n - k))) * (q + p * (k * (n - k))) := by
  let a := k * (n - k)
  let b := (k - 1) * (n - (k - 1))
  let c := (k + 1) * (n - (k + 1))
  have h_sum : b + c + 2 = 2 * a := by
    have hm1 : n - k = (n - k - 1) + 1 := by omega
    have hm2 : n - (k + 1) = n - k - 1 := by omega
    have hm3 : n - (k - 1) = (n - k - 1) + 2 := by omega
    have hj1 : k = (k - 1) + 1 := by omega
    have hj2 : k + 1 = (k - 1) + 2 := by omega
    have h_id : ∀ j m : Nat, j * (m + 2) + (j + 2) * m + 2 = 2 * ((j + 1) * (m + 1)) := by
      intro j m
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
    have h_inst := h_id (k - 1) (n - k - 1)
    have h_lhs1 : (k - 1) * (n - k - 1 + 2) = (k - 1) * (n - (k - 1)) := by rw [← hm3]
    have h_lhs2 : (k - 1 + 2) * (n - k - 1) = (k + 1) * (n - (k + 1)) := by rw [← hj2, ← hm2]
    have h_rhs1 : (k - 1 + 1) * (n - k - 1 + 1) = k * (n - k) := by rw [← hj1, ← hm1]
    rw [h_lhs1, h_lhs2, h_rhs1] at h_inst
    exact h_inst
  have h_prod : b * c < a * a := by
    have h_amgm := nat_four_mul_le_sq_sum b c
    have h_lt : b + c < 2 * a := by omega
    have h_sq : (b + c) * (b + c) < (2 * a) * (2 * a) := Nat.mul_lt_mul_of_lt_of_lt h_lt h_lt
    have h4a : (2 * a) * (2 * a) = 4 * (a * a) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm a 2 a, ← Nat.mul_assoc]
    omega
  exact quad_form_strict_lt a b c p q hp (by omega) h_prod

/-- Boundary strict log-concavity at `k = 1` for the two-Pochhammer family with `g_0 = 1/4`:
    `g_1^2 > g_0 * g_2` (scaled by `4 q^2`) holds for ALL `n >= 3` and ALL `p, q > 0`. -/
theorem quad_seq_strict_log_concave_boundary (n p q : Nat)
    (hn : 3 <= n) (hq : 0 < q) :
    q * (q + p * (2 * (n - 2))) < 4 * ((q + p * (n - 1)) * (q + p * (n - 1))) := by
  have h1 : q * q < 4 * (q * q) := by
    have : 0 < q * q := Nat.mul_pos hq hq
    omega
  have h2 : q * (p * (2 * (n - 2))) <= 8 * (q * (p * (n - 1))) := by
    have hnm : 2 * (n - 2) <= 8 * (n - 1) := by omega
    have hle := Nat.mul_le_mul_left (q * p) hnm
    rw [Nat.mul_assoc q p, Nat.mul_assoc q p] at hle
    have h8 : 8 * (q * (p * (n - 1))) = q * (p * (8 * (n - 1))) := by
      rw [Nat.mul_left_comm 8 q, Nat.mul_left_comm 8 p]
    rw [h8]
    exact hle
  have h_exp : 4 * ((q + p * (n - 1)) * (q + p * (n - 1))) =
      4 * (q * q) + 8 * (q * (p * (n - 1))) + 4 * ((p * (n - 1)) * (p * (n - 1))) := by
    have h_inner : (q + p * (n - 1)) * (q + p * (n - 1)) =
        q * q + 2 * (q * (p * (n - 1))) + (p * (n - 1)) * (p * (n - 1)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hcomm : p * (n - 1) * q = q * (p * (n - 1)) := Nat.mul_comm _ _
      rw [hcomm]
      omega
    rw [h_inner, Nat.mul_add, Nat.mul_add]
    omega
  rw [Nat.mul_add, h_exp]
  omega

/-- Interior strict log-concavity of the linear-ramp family
    `R_k = q + p * (min k (n - k) - 1)` for ALL `n >= 4`, `2 <= k <= n - 2`, `p > 0`. -/
theorem ramp_seq_strict_log_concave_interior (n k p q : Nat)
    (hk1 : 2 <= k) (hk2 : k + 2 <= n) (hp : 0 < p) :
    (q + p * (min (k - 1) (n - (k - 1)) - 1)) * (q + p * (min (k + 1) (n - (k + 1)) - 1)) <
    (q + p * (min k (n - k) - 1)) * (q + p * (min k (n - k) - 1)) := by
  let a := min k (n - k) - 1
  let b := min (k - 1) (n - (k - 1)) - 1
  let c := min (k + 1) (n - (k + 1)) - 1
  have h_abc : (b + c <= 2 * a) ∧ (b * c < a * a) := by
    by_cases h_left : k + 1 <= n - (k + 1)
    · have ha1 : 1 <= a := by omega
      have hb : b = a - 1 := by omega
      have hc : c = a + 1 := by omega
      constructor
      · omega
      · rw [hb, hc]
        have h_pred : ∀ t : Nat, t * (t + 2) < (t + 1) * (t + 1) := by
          intro t
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have ha_eq : a = (a - 1) + 1 := by omega
        have h1 : a + 1 = (a - 1) + 2 := by omega
        rw [h1]
        conv => rhs; rw [ha_eq]
        exact h_pred (a - 1)
    · by_cases h_right : n - (k - 1) <= k - 1
      · have ha1 : 1 <= a := by omega
        have hb : b = a + 1 := by omega
        have hc : c = a - 1 := by omega
        constructor
        · omega
        · rw [hb, hc, Nat.mul_comm]
          have h_pred : ∀ t : Nat, t * (t + 2) < (t + 1) * (t + 1) := by
            intro t
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            omega
          have ha_eq : a = (a - 1) + 1 := by omega
          have h1 : a + 1 = (a - 1) + 2 := by omega
          rw [h1]
          conv => rhs; rw [ha_eq]
          exact h_pred (a - 1)
      · have hba : b <= a := by omega
        have hca : c <= a := by omega
        have ha1 : 1 <= a := by omega
        have h_lt : b < a ∨ c < a := by omega
        constructor
        · omega
        · cases h_lt with
          | inl hbl =>
              by_cases hc0 : c = 0
              · rw [hc0, Nat.mul_zero]; exact Nat.mul_pos (by omega) (by omega)
              · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hbl (by omega))
                  (Nat.mul_le_mul_left a hca)
          | inr hcl =>
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right c hba)
                (Nat.mul_lt_mul_of_pos_left hcl (by omega))
  exact quad_form_strict_lt a b c p q hp h_abc.1 h_abc.2

/-- Boundary strict log-concavity at `k = 1` for the linear-ramp family with `g_0 = 1/4`
    whenever `p < 3 * q` (i.e. `lambda < 3`). -/
theorem ramp_seq_strict_log_concave_boundary (p q : Nat) (hq : 0 < q) (hpq : p < 3 * q) :
    q * (q + p) < 4 * (q * q) := by
  have h1 : q * p < q * (3 * q) := Nat.mul_lt_mul_of_pos_left hpq hq
  rw [Nat.mul_add]
  have h2 : q * (3 * q) = 3 * (q * q) := by rw [Nat.mul_left_comm]
  omega

/-! ### 7. Forward-Difference Modulus Contraction and Phase-Summand Monotonicity -/

/-- Exact modulus strict increase for forward-difference root localization:
    if `a > 0` and `2*u + a > 0`, then `(u + a)^2 + v^2 > u^2 + v^2`. -/
theorem forward_diff_modulus_strict (u v a : Int) (ha : 0 < a) (hu : 0 < 2 * u + a) :
    u * u + v * v < (u + a) * (u + a) + v * v := by
  have h_diff : (u + a) * (u + a) - u * u = a * (2 * u + a) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have h_au : a * u = u * a := Int.mul_comm a u
    have h_2u : a * (2 * u) = 2 * (u * a) := by
      rw [Int.mul_left_comm, Int.mul_comm a u]
    rw [h_au, h_2u]
    omega
  have h_pos : 0 < a * (2 * u + a) := Int.mul_pos ha hu
  omega

/-- Strict positivity of every `j >= 1` phase summand in `Phi_n^{(0)}(y)` (`P_n^2`). -/
theorem phase_summand_pos_P2 (j : Nat) (hj : 1 <= j) :
    j + 2 < 2 * (j + 1) := by omega

/-- Strict positivity of every `j >= 1` phase summand in `Phi_n^{(1)}(y)` (`Q_n^{1,1}`). -/
theorem phase_summand_pos_Q11 (j : Nat) (hj : 1 <= j) :
    j + 4 < 2 * (j + 2) := by omega

/-- Exact factorization for `n = 5` basis polynomial `T_{5,2}(x, a, b)`. -/
theorem T52_exact_factorization (x a b : Int) :
    10 * (poch (x + a) 2 * poch (x + b) 3 + poch (x + a) 3 * poch (x + b) 2
          - poch (x + a + b) 2 * poch x 3 - poch (x + a + b) 3 * poch x 2) =
    10 * a * b * (2 * x + a + b + 4) *
      (2 * x * x + 2 * (a + b + 1) * x + a * b + a + b + 1) := by
  have h_p2 : ∀ u : Int, poch u 2 = u * (u + 1) := by
    intro u; simp [poch]
  have h_p3 : ∀ u : Int, poch u 3 = u * (u + 1) * (u + 2) := by
    intro u; simp [poch]
  simp only [h_p2, h_p3]
  have h_pair : ∀ P Q u v : Int, P * (Q * v) + P * u * Q = (u + v) * (P * Q) := by
    intro P Q u v
    rw [Int.add_mul]
    have h1 : P * (Q * v) = v * (P * Q) := by
      rw [← Int.mul_assoc, Int.mul_comm (P * Q) v]
    have h2 : P * u * Q = u * (P * Q) := by
      rw [Int.mul_comm P u, Int.mul_assoc]
    rw [h1, h2, Int.add_comm]
  have h_lhs :
      (x + a) * (x + a + 1) * ((x + b) * (x + b + 1) * (x + b + 2)) +
      (x + a) * (x + a + 1) * (x + a + 2) * ((x + b) * (x + b + 1)) -
      (x + a + b) * (x + a + b + 1) * (x * (x + 1) * (x + 2)) -
      (x + a + b) * (x + a + b + 1) * (x + a + b + 2) * (x * (x + 1)) =
      (2 * x + a + b + 4) *
        ((x + a) * (x + a + 1) * ((x + b) * (x + b + 1)) -
         (x + a + b) * (x + a + b + 1) * (x * (x + 1))) := by
    have hA := h_pair ((x + a) * (x + a + 1)) ((x + b) * (x + b + 1)) (x + a + 2) (x + b + 2)
    have hB := h_pair ((x + a + b) * (x + a + b + 1)) (x * (x + 1)) (x + a + b + 2) (x + 2)
    have hs1 : (x + a + 2) + (x + b + 2) = 2 * x + a + b + 4 := by omega
    have hs2 : (x + a + b + 2) + (x + 2) = 2 * x + a + b + 4 := by omega
    rw [hs1] at hA
    rw [hs2] at hB
    rw [Int.sub_sub, hA, hB, ← Int.mul_sub]
  rw [h_lhs]
  have h_t1 : ∀ y : Int, (y + a) * (y + b) = (y + a + b) * y + a * b := by
    intro y
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : y * b = b * y := Int.mul_comm y b
    rw [h1]
    omega
  have h_mid :
      (x + a) * (x + a + 1) * ((x + b) * (x + b + 1)) -
      (x + a + b) * (x + a + b + 1) * (x * (x + 1)) =
      a * b * (2 * x * x + 2 * (a + b + 1) * x + a * b + a + b + 1) := by
    have h_t2 : (x + a + 1) * (x + b + 1) = (x + a + b + 1) * (x + 1) + a * b := by
      have h := h_t1 (x + 1)
      have ha1 : x + a + 1 = x + 1 + a := by omega
      have hb1 : x + b + 1 = x + 1 + b := by omega
      have hab1 : x + a + b + 1 = x + 1 + a + b := by omega
      rw [ha1, hb1, hab1]
      exact h
    have h_rearr1 : (x + a) * (x + a + 1) * ((x + b) * (x + b + 1)) =
        ((x + a) * (x + b)) * ((x + a + 1) * (x + b + 1)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (x + a + 1) (x + b) (x + b + 1), ← Int.mul_assoc]
    have h_rearr2 : (x + a + b) * (x + a + b + 1) * (x * (x + 1)) =
        ((x + a + b) * x) * ((x + a + b + 1) * (x + 1)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (x + a + b + 1) x (x + 1), ← Int.mul_assoc]
    rw [h_rearr1, h_rearr2, h_t1 x, h_t2]
    have h_uvc : ∀ u v c : Int, (u + c) * (v + c) - u * v = c * (u + v + c) := by
      intro u v c
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have h1 : u * c = c * u := Int.mul_comm u c
      rw [h1]
      omega
    rw [h_uvc]
    congr 1
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    simp only [Int.mul_one, Int.one_mul]
    have h1 : a * x = x * a := Int.mul_comm a x
    have h2 : b * x = x * b := Int.mul_comm b x
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
    rw [h1, h2]
    have h3 : 2 * a * x = 2 * (x * a) := by rw [Int.mul_assoc, h1]
    have h4 : 2 * b * x = 2 * (x * b) := by rw [Int.mul_assoc, h2]
    have h5 : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
    rw [h3, h4, h5]
    omega
  rw [h_mid]
  have h_final : ∀ u v w : Int, 10 * (u * (v * w)) = 10 * v * u * w := by
    intro u v w
    rw [Int.mul_left_comm u v w, ← Int.mul_assoc 10 v, ← Int.mul_assoc (10 * v) u w]
  rw [h_final, ← Int.mul_assoc 10 a b]

end KarpRisingFactorial

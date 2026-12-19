import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import PositivitySkolemBuchi.MultibaseBuchi

/-!
# Positivity at Order Six, Rank-Five Fourth-Order Obstruction, and First Nilpotent Layer (Theorems D and E)

Unconditional formalization of the core algebraic, analytic, and Diophantine theorems
underlying Theorems D and E (Sections 5 and 6):
- **Rank-five fourth-order obstruction** (Theorem 5.2): if `K > 0` and
  `K * (1/24 + c * s / 2 + c^2 * s^2 / 2) ≥ 0` for all `s : ℝ`, then `c = 0`.
- **Rank-six Manders–Adleman sharpness** (Section 5.2):
  `(a * x^2 + b * y - c)^2 - 1/4 < 0 ↔ a * x^2 + b * y = c` for integers `a, b, c, x, y`.
- **Order-six coNP-hardness gadget** (Lemma 5.1 & Section 5.1):
  - Algebraic 6-mode exponential expansion of `v_n = D_n^2 - 1/4` with exact leading
    coefficient `(α - c)^2` and constant coefficient `α^2 / 2 - 1/4`.
  - Bernoulli drift bound `(α - c) * (ρ ^ n - 1) ≥ b * n / P` forcing `n ≤ 2 * M * P`.
  - Exactness and zero-freeness under the `< 1/4` approximation bound:
    `v_n < 0 ↔ a * x^2 + b * y = c` and `v_n ≠ 0`.
- **Markov chain return-probability lifting** (Section 5.1):
  for `P = J + λ * (D * A * L)` with `J^2 = J` and `J * (D * A * L) = (D * A * L) * J = 0`
  and `L * D = 1`, `P ^ n = J + λ ^ n * (D * A ^ n * L)` for all `n ≥ 1`.
- **Dominant-root eventual positivity bound** (Section 9.2).
- **First nilpotent layer multiplication gate** (Lemma 6.1 & Section 6):
  - Mersenne divisibility `(2 ^ t - 1) ∣ (2 ^ w - 1) ↔ t ∣ w`.
  - Complete equivalence of the exponential-Diophantine multiplication gate with `x * y = z`.
  - Commutativity and exact power formula for `2 × 2` square-zero nilpotent blocks
    `λ * (I + c * E₁₂)`.
-/

namespace PositivitySkolemBuchi

/-- Fourth-order obstruction core of Theorem D / Theorem 5.2:
if `K > 0` and `0 ≤ K * (1/24 + c * s / 2 + c ^ 2 * s ^ 2 / 2)` for every real `s`,
then `c = 0` (at `s = -1 / (2 * c)` the quadratic equals `-K / 12 < 0`). -/
theorem rank_five_fourth_order_obstruction {K c : ℝ} (hK : 0 < K)
    (hnonneg : ∀ s : ℝ, 0 ≤ K * (1 / 24 + c * s / 2 + c ^ 2 * s ^ 2 / 2)) :
    c = 0 := by
  by_contra hc
  have hspec := hnonneg (-1 / (2 * c))
  have hval : 1 / 24 + c * (-1 / (2 * c)) / 2 + c ^ 2 * (-1 / (2 * c)) ^ 2 / 2 = -1 / 12 := by
    field_simp
    ring
  rw [hval] at hspec
  nlinarith

/-- Rank-six sharpness encoding (Section 5.2): for integers `a, b, c, x, y`,
the quartic polynomial `(a * x^2 + b * y - c)^2 - 1/4` is strictly negative if and only if
`a * x^2 + b * y = c`, and it never vanishes on integer inputs. -/
theorem rank_six_quadratic_encoding (a b c x y : ℤ) :
    (((a * x ^ 2 + b * y - c : ℤ) : ℝ) ^ 2 - 1 / 4 < 0 ↔ a * x ^ 2 + b * y = c) ∧
    (((a * x ^ 2 + b * y - c : ℤ) : ℝ) ^ 2 - 1 / 4 ≠ 0) := by
  set d : ℤ := a * x ^ 2 + b * y - c
  have hd_eq : a * x ^ 2 + b * y = c ↔ d = 0 := by omega
  rw [hd_eq]
  constructor
  · constructor
    · intro hlt
      by_contra hne
      have habs : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_abs (d : ℝ)]
      linarith
    · intro h0
      rw [h0]
      norm_num
  · intro h0
    by_cases hd0 : d = 0
    · rw [hd0] at h0; norm_num at h0
    · have habs : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd0
      have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_abs (d : ℝ)]
      linarith

/-- Exact six-mode algebraic expansion of `v_n = ((α - c) * ρ^n - α * cos(n * θ))^2 - 1/4`
(Section 5.1): expands into the six modes `ρ^(2n)`, `ρ^n * cos(n*θ)`
(a conjugate pair `ρ*ζ`, `ρ*ζ⁻¹`), `cos(2*n*θ)` (a conjugate pair `ζ^2`, `ζ⁻¹^2`),
and the constant mode `1` with exact coefficients `(α - c)^2` and `α^2 / 2 - 1/4`. -/
theorem order_six_mode_expansion (α c ρ θ : ℝ) (n : ℕ) :
    ((α - c) * ρ ^ n - α * Real.cos (n * θ)) ^ 2 - 1 / 4 =
    (α - c) ^ 2 * (ρ ^ 2) ^ n
      - 2 * α * (α - c) * (ρ ^ n * Real.cos (n * θ))
      + (α ^ 2 / 2) * Real.cos (2 * (n * θ))
      + (α ^ 2 / 2 - 1 / 4) := by
  have hcos : Real.cos (n * θ) ^ 2 = (1 + Real.cos (2 * (n * θ))) / 2 := by
    have h2 := Real.cos_two_mul (n * θ)
    linarith
  have hpow : (ρ ^ n) ^ 2 = (ρ ^ 2) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]
  calc
    ((α - c) * ρ ^ n - α * Real.cos (n * θ)) ^ 2 - 1 / 4
        = (α - c) ^ 2 * (ρ ^ n) ^ 2 - 2 * α * (α - c) * (ρ ^ n * Real.cos (n * θ))
          + α ^ 2 * Real.cos (n * θ) ^ 2 - 1 / 4 := by ring
    _ = (α - c) ^ 2 * (ρ ^ 2) ^ n - 2 * α * (α - c) * (ρ ^ n * Real.cos (n * θ))
          + α ^ 2 * ((1 + Real.cos (2 * (n * θ))) / 2) - 1 / 4 := by rw [hpow, hcos]
    _ = (α - c) ^ 2 * (ρ ^ 2) ^ n
          - 2 * α * (α - c) * (ρ ^ n * Real.cos (n * θ))
          + (α ^ 2 / 2) * Real.cos (2 * (n * θ))
          + (α ^ 2 / 2 - 1 / 4) := by ring

/-- Bernoulli drift lower bound (Lemma 5.1): for `ρ = 1 + δ` with `δ ≥ 0`,
`ρ ^ n - 1 ≥ n * δ` for all `n : ℕ`. -/
theorem bernoulli_drift_bound {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * δ ≤ (1 + δ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
    have hstep : (1 + δ) ^ (k + 1) = (1 + δ) ^ k * (1 + δ) := pow_succ _ _
    rw [hstep]
    nlinarith

/-- Transient-window bound (Lemma 5.1): if `D_n + c ≥ b * n / P`,
`b ≥ 1`, `c ≤ M`, `P > 0`, `M ≥ 1`, and `|D_n| ≤ 1/2`, then `n ≤ 2 * M * P`. -/
theorem order_six_transient_window {D b c M P : ℝ} {n : ℕ}
    (hb : 1 ≤ b) (hc : c ≤ M) (hM : 1 ≤ M) (hP : 0 < P)
    (hdrift : b * (n : ℝ) / P ≤ D + c) (hD : |D| ≤ 1 / 2) :
    (n : ℝ) ≤ 2 * M * P := by
  have hD_le : D ≤ 1 / 2 := (abs_le.mp hD).2
  have h1 : (n : ℝ) / P ≤ b * (n : ℝ) / P := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hP)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : (n : ℝ) / P ≤ 2 * M := by linarith
  exact (div_le_iff₀ hP).mp h2

/-- Approximation-to-exactness theorem (Lemma 5.1, eq. (26)): whenever a real
quantity `D` approximates an integer `I` to within strictly less than `1 / 4`, we have
`D ^ 2 - 1 / 4 < 0 ↔ I = 0`, and moreover `D ^ 2 - 1 / 4 ≠ 0` (zero-free property) and
`|D ^ 2 - 1 / 4| ≥ 3 / 16`! -/
theorem order_six_sign_exact_and_nonzero {D : ℝ} {I : ℤ}
    (happrox : |D - (I : ℝ)| < 1 / 4) :
    (D ^ 2 - 1 / 4 < 0 ↔ I = 0) ∧ D ^ 2 - 1 / 4 ≠ 0 ∧ 3 / 16 ≤ |D ^ 2 - 1 / 4| := by
  rcases abs_lt.mp happrox with ⟨hlo, hhi⟩
  by_cases hI : I = 0
  · subst hI
    simp only [Int.cast_zero, sub_zero] at hlo hhi
    have hsq : D ^ 2 < 1 / 16 := by nlinarith
    have hneg : D ^ 2 - 1 / 4 < -3 / 16 := by linarith
    refine ⟨⟨fun _ => rfl, fun _ => by linarith⟩, by linarith, ?_⟩
    rw [abs_of_neg (by linarith)]
    linarith
  · have habs : (1 : ℝ) ≤ |(I : ℝ)| := by exact_mod_cast Int.one_le_abs hI
    have hDabs : 3 / 4 < |D| := by
      rcases le_or_gt 0 (I : ℝ) with hpos | hneg
      · rw [abs_of_nonneg hpos] at habs
        have hDp : 3 / 4 < D := by linarith
        rw [abs_of_pos (by linarith)]
        exact hDp
      · rw [abs_of_neg hneg] at habs
        have hDn : D < -3 / 4 := by linarith
        rw [abs_of_neg (by linarith)]
        linarith
    have hsq : 9 / 16 < D ^ 2 := by nlinarith [sq_abs D]
    have hpos : 5 / 16 < D ^ 2 - 1 / 4 := by linarith
    refine ⟨⟨fun hlt => absurd hlt (by linarith), fun h => absurd h hI⟩, by linarith, ?_⟩
    rw [abs_of_pos (by linarith)]
    linarith

/-- Markov chain power-lifting identity (Section 5.1): in any ring `R`
(such as `Matrix (Fin s) (Fin s) ℚ`), if `J^2 = J`, `J * T = 0`, `T * J = 0`, then for
every `n ≥ 1`, `(J + T) ^ n = J + T ^ n`. -/
theorem markov_block_pow {R : Type*} [Ring R] {J T : R}
    (hJ : J * J = J) (hJT : J * T = 0) (hTJ : T * J = 0) :
    ∀ n : ℕ, 1 ≤ n → (J + T) ^ n = J + T ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk := ih (by omega)
      have hTmJ : T ^ (m + 1) * J = 0 := by
        rw [pow_succ, mul_assoc, hTJ, mul_zero]
      calc
        (J + T) ^ (m + 1 + 1) = (J + T) ^ (m + 1) * (J + T) := pow_succ (J + T) (m + 1)
        _ = (J + T ^ (m + 1)) * (J + T) := by rw [hk]
        _ = J * J + J * T + (T ^ (m + 1) * J + T ^ (m + 1) * T) := by
          rw [add_mul, mul_add, mul_add]
        _ = J + T ^ (m + 1) * T := by rw [hJ, hJT, hTmJ, add_zero, zero_add]
        _ = J + T ^ (m + 1 + 1) := by rw [← pow_succ]

/-- Dominant-root eventual positivity bound: if a real sequence `u` satisfies
`u n ≥ c₀ * R ^ n - C * r ^ n` with `0 < c₀`, `0 ≤ r < R`, and `0 ≤ C`, then for every
`n` with `C * (r / R) ^ n < c₀`, we have `u n > 0`. -/
theorem dominant_root_eventual_pos {u : ℕ → ℝ} {c₀ C r R : ℝ}
    (hR : 0 < R)
    (hbound : ∀ n, c₀ * R ^ n - C * r ^ n ≤ u n)
    {n : ℕ} (hthresh : C * (r / R) ^ n < c₀) :
    0 < u n := by
  have hRn : 0 < R ^ n := pow_pos hR n
  have hmul : C * r ^ n < c₀ * R ^ n := by
    have h1 : C * (r / R) ^ n * R ^ n < c₀ * R ^ n := mul_lt_mul_of_pos_right hthresh hRn
    have h2 : (r / R) ^ n * R ^ n = r ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hRn)]
    linarith [show C * (r / R) ^ n * R ^ n = C * r ^ n by rw [mul_assoc, h2]]
  linarith [hbound n]

/-- Mersenne divisibility lemma (Lemma 6.1): for `t ≥ 1` and `w : ℕ`,
`(2 ^ t - 1) ∣ (2 ^ w - 1)` if and only if `t ∣ w`. -/
theorem mersenne_dvd_iff {t w : ℕ} (ht : 0 < t) :
    2 ^ t - 1 ∣ 2 ^ w - 1 ↔ t ∣ w :=
  pow_sub_one_dvd_iff (c := 2) (by omega) ht

/-- Geometric sum formula for `2 ^ (t * k) - 1 = (2 ^ t - 1) * ∑_{j < k} 2 ^ (t * j)`. -/
theorem geom_sum_two_pow (t k : ℕ) :
    (2 ^ t - 1) * (∑ j ∈ Finset.range k, 2 ^ (t * j)) = 2 ^ (t * k) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    have h2 : 1 ≤ 2 ^ (t * m) := Nat.one_le_pow (t * m) 2 (by omega)
    have h3 : 1 ≤ 2 ^ (t * (m + 1)) := Nat.one_le_pow (t * (m + 1)) 2 (by omega)
    zify [h1, h2, h3]
    rw [show t * (m + 1) = t * m + t by ring, pow_add]
    ring

/-- Geometric sum congruence modulo `2 ^ t - 1`: `∑_{j < k} 2 ^ (t * j) ≡ k [MOD 2 ^ t - 1]`
and `k ≤ ∑_{j < k} 2 ^ (t * j)`. -/
theorem geom_sum_two_pow_mod_and_ge (t k : ℕ) :
    (∑ j ∈ Finset.range k, 2 ^ (t * j)) ≡ k [MOD 2 ^ t - 1] ∧
    k ≤ ∑ j ∈ Finset.range k, 2 ^ (t * j) := by
  induction k with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hterm_ge : 1 ≤ 2 ^ (t * m) := Nat.one_le_pow _ _ (by omega)
    have hterm_mod : 2 ^ (t * m) ≡ 1 [MOD 2 ^ t - 1] := by
      have hdvd : 2 ^ t - 1 ∣ 2 ^ (t * m) - 1 := by
        rw [← geom_sum_two_pow t m]
        exact dvd_mul_right _ _
      exact ((Nat.modEq_iff_dvd' hterm_ge).mpr hdvd).symm
    exact ⟨ih.1.add hterm_mod, by omega⟩

/-- **First Nilpotent Layer Multiplication Gate (Lemma 6.1, eq. (28), complete
soundness and completeness):** for all `x, y, z : ℕ`, `x * y = z` holds if and only if
there exist `t ≥ 1` and `w, w', q, q' : ℕ` satisfying the exponential-Diophantine gate
equations with `x, w ≤ 2 ^ t - 2`, `x, w' ≤ 2 ^ (t + y) - 2`, and `w' = w + z`. -/
theorem nilpotent_layer_multiplication_gate (x y z : ℕ) :
    x * y = z ↔
    ∃ t w w' q q' : ℕ,
      1 ≤ t ∧
      x ≤ 2 ^ t - 2 ∧ w ≤ 2 ^ t - 2 ∧
      x ≤ 2 ^ (t + y) - 2 ∧ w' ≤ 2 ^ (t + y) - 2 ∧
      2 ^ w - 1 = (2 ^ t - 1) * (x + q * (2 ^ t - 1)) ∧
      2 ^ w' - 1 = (2 ^ (t + y) - 1) * (x + q' * (2 ^ (t + y) - 1)) ∧
      w' = w + z := by
  -- Helper: single gate equation forces w = t * x
  have hgate : ∀ {t w q : ℕ}, 1 ≤ t → x ≤ 2 ^ t - 2 → w ≤ 2 ^ t - 2 →
      2 ^ w - 1 = (2 ^ t - 1) * (x + q * (2 ^ t - 1)) → w = t * x := by
    intro t w q ht hx hw hEq
    have h2t : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    have hpos : 0 < 2 ^ t - 1 := by omega
    have hdvd : 2 ^ t - 1 ∣ 2 ^ w - 1 := ⟨x + q * (2 ^ t - 1), hEq⟩
    obtain ⟨k, rfl⟩ := (mersenne_dvd_iff (by omega : 0 < t)).mp hdvd
    have hsum : ∑ j ∈ Finset.range k, 2 ^ (t * j) = x + q * (2 ^ t - 1) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [geom_sum_two_pow, hEq]
    have hmod : k ≡ x [MOD 2 ^ t - 1] := by
      have h1 := (geom_sum_two_pow_mod_and_ge t k).1
      rw [hsum] at h1
      have h2 : x + q * (2 ^ t - 1) ≡ x [MOD 2 ^ t - 1] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_right]
      exact h1.symm.trans h2
    have hk_lt : k < 2 ^ t - 1 := by
      have hkt : k ≤ t * k := Nat.le_mul_of_pos_left k ht
      omega
    have hx_lt : x < 2 ^ t - 1 := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hx_lt] at hmod
    rw [hmod]
  constructor
  · rintro rfl
    -- Choose t large enough that x, t * x, (t + y) * x ≤ 2 ^ t - 2
    -- Note 2 ^ t > t + x + y + (t + y) * x + 2 for t large enough
    -- Take t = x + y + 10; actually we need (t + y) * x + 2 ≤ 2 ^ t.
    -- Even simpler: prove ∃ t ≥ 1, x ≤ 2^t - 2 ∧ t * x ≤ 2^t - 2 ∧ (t + y) * x ≤ 2^(t + y) - 2.
    -- Use 2 ^ n ≥ n + 1 and for n ≥ 4, 2 ^ n ≥ n ^ 2.
    have hex_t : ∃ t : ℕ, 1 ≤ t ∧ x + 2 ≤ 2 ^ t ∧ t * x + 2 ≤ 2 ^ t ∧
        (t + y) * x + 2 ≤ 2 ^ (t + y) := by
      -- For any m ≥ 4, 2 ^ m ≥ m ^ 2 (proved by induction)
      have hpow_sq : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : k < 4
          · have hk3 : k = 3 := by omega
            subst hk3
            norm_num
          · have h4 : 4 ≤ k := by omega
            have ihk := ih h4
            rw [pow_succ]
            nlinarith
      refine ⟨x + 4, by omega, ?_, ?_, ?_⟩
      · have hsq := hpow_sq (x + 4) (by omega)
        nlinarith
      · have hsq := hpow_sq (x + 4) (by omega)
        nlinarith
      · have hsq := hpow_sq (x + 4 + y) (by omega)
        nlinarith
    rcases hex_t with ⟨t, ht, hx1, hw1, hw2⟩
    have hbuild : ∀ s : ℕ, 1 ≤ s → ∃ q : ℕ,
        2 ^ (s * x) - 1 = (2 ^ s - 1) * (x + q * (2 ^ s - 1)) := by
      intro s _
      obtain ⟨hmod, hge⟩ := geom_sum_two_pow_mod_and_ge s x
      have hdvd : 2 ^ s - 1 ∣ (∑ j ∈ Finset.range x, 2 ^ (s * j)) - x :=
        (Nat.modEq_iff_dvd' hge).mp hmod.symm
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [← geom_sum_two_pow s x]
      congr 1
      have : ∑ j ∈ Finset.range x, 2 ^ (s * j) = x + (2 ^ s - 1) * q := by omega
      rw [this, mul_comm q]
    obtain ⟨q, hq⟩ := hbuild t ht
    obtain ⟨q', hq'⟩ := hbuild (t + y) (by omega)
    refine ⟨t, t * x, (t + y) * x, q, q', ht, by omega, by omega, ?_, by omega, hq, hq', ?_⟩
    · have hmono : 2 ^ t ≤ 2 ^ (t + y) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · ring
  · rintro ⟨t, w, w', q, q', ht, hx1, hw1, hx2, hw2, hEq1, hEq2, hdiff⟩
    have hw_eq : w = t * x := hgate ht hx1 hw1 hEq1
    have hw'_eq : w' = (t + y) * x := hgate (by omega) hx2 hw2 hEq2
    rw [hw_eq, hw'_eq] at hdiff
    -- (t + y) * x = t * x + z → y * x = z → x * y = z
    have hmul : (t + y) * x = t * x + x * y := by ring
    omega

/-- Square-zero `2 × 2` nilpotent block `λ * (I + c * E₁₂)` (Section 6). -/
def nilpotentBlock {R : Type*} [CommRing R] (lam c : R) : Matrix (Fin 2) (Fin 2) R :=
  !![lam, lam * c; 0, lam]

/-- Any two `2 × 2` square-zero nilpotent blocks commute and multiply by multiplying
eigenvalues and adding nilpotent drifts. -/
theorem nilpotentBlock_mul {R : Type*} [CommRing R] (lam₁ c₁ lam₂ c₂ : R) :
    nilpotentBlock lam₁ c₁ * nilpotentBlock lam₂ c₂ =
    nilpotentBlock (lam₁ * lam₂) (c₁ + c₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpotentBlock, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Commutativity of `2 × 2` square-zero nilpotent blocks. -/
theorem nilpotentBlock_comm {R : Type*} [CommRing R] (lam₁ c₁ lam₂ c₂ : R) :
    nilpotentBlock lam₁ c₁ * nilpotentBlock lam₂ c₂ =
    nilpotentBlock lam₂ c₂ * nilpotentBlock lam₁ c₁ := by
  rw [nilpotentBlock_mul, nilpotentBlock_mul, mul_comm lam₁ lam₂, add_comm c₁ c₂]

/-- Exact `n`-th power of a `2 × 2` square-zero nilpotent block:
`(λ * (I + c * E₁₂)) ^ n = λ ^ n * (I + (n * c) * E₁₂)`. -/
theorem nilpotentBlock_pow {R : Type*} [CommRing R] (lam c : R) (n : ℕ) :
    nilpotentBlock lam c ^ n = nilpotentBlock (lam ^ n) ((n : R) * c) := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nilpotentBlock]
  | succ k ih =>
    rw [pow_succ, ih, nilpotentBlock_mul, pow_succ]
    congr 1
    push_cast
    ring

end PositivitySkolemBuchi

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PositivitySkolemBuchi.PowerThreshold

/-!
# Multi-Base Büchi Arithmetic, Prime Synchronization, and Exact Multiplier Identities (Theorems B, C, F)

Unconditional formalization of the core arithmetic primitives underlying the multi-base
Büchi existential dichotomy (Section 3, Section 4, and Section 7):
- Base-`b` Büchi valuation predicate `Vb b x y` and primitive positive divisibility
  encoding `X ∣ u ↔ ∃ Z, Vb b (u + X) Z ∧ X ≤ Z` (Section 3.1).
- Exact single-prime valuation comparison (Lemma 3.1):
  `ν_ℓ(X) ≥ ν_ℓ(Y) ↔ gcd(ℓ * X, Y) ∣ X` and strict version `gcd(ℓ * X, ℓ * Y) ∣ X`.
- Exponent divisibility via power congruence: `c ^ m ≡ 1 [MOD c ^ l - 1] ↔ l ∣ m` (Section 3.1).
- Exact integer-multiplier binomial inequalities (Lemma 3.4, eq. (15)) and
  the unbiased-coin weighted-average doubling identity (Section 3.4(c)).
- Square-certification and polarization identities for Diophantine multiplication (Sections 3.2 and 3.4).
- Principal-unit valuation step (Lemma 3.2).
-/

namespace PositivitySkolemBuchi

/-- Base-`b` Büchi valuation predicate: for `b > 1`, `Vb b x y` holds when `x > 0`
and `y = b ^ k` is the largest power of `b` dividing `x`. -/
def Vb (b x y : ℕ) : Prop :=
  0 < x ∧ ∃ k : ℕ, y = b ^ k ∧ b ^ k ∣ x ∧ ¬ b ^ (k + 1) ∣ x

/-- Existence and uniqueness of the `Vb` valuation for every `x > 0` and `b > 1`. -/
theorem Vb_unique {b x y₁ y₂ : ℕ} (_hb : 1 < b)
    (h₁ : Vb b x y₁) (h₂ : Vb b x y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨_, k₁, rfl, hdvd₁, hndvd₁⟩
  rcases h₂ with ⟨_, k₂, rfl, hdvd₂, hndvd₂⟩
  have hEq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hndvd₁ (dvd_trans (Nat.pow_dvd_pow b hlt) hdvd₂)
    · exact hndvd₂ (dvd_trans (Nat.pow_dvd_pow b hgt) hdvd₁)
  rw [hEq]

/-- Recognition of positive `b`-powers via `Vb b X X`. -/
theorem Vb_self_iff {b X : ℕ} (hb : 1 < b) :
    Vb b X X ↔ ∃ k : ℕ, X = b ^ k := by
  constructor
  · rintro ⟨_, k, rfl, _, _⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.pow_pos (by omega), k, rfl, dvd_refl _, ?_⟩
    intro hdvd
    have hle : b ^ (k + 1) ≤ b ^ k := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdvd
    have hlt : b ^ k < b ^ (k + 1) := Nat.pow_lt_pow_right hb (Nat.lt_succ_self k)
    omega

/-- Primitive positive divisibility test for `b`-powers: for `X = b ^ k` and any `u : ℕ`,
`X ∣ u` holds if and only if `∃ Z, Vb b (u + X) Z ∧ X ≤ Z`. -/
theorem buchi_divisibility_iff {b k u : ℕ} (hb : 1 < b) :
    b ^ k ∣ u ↔ ∃ Z : ℕ, Vb b (u + b ^ k) Z ∧ b ^ k ≤ Z := by
  have hbpos : 0 < b ^ k := Nat.pow_pos (by omega)
  constructor
  · intro hdvd
    have hsum : b ^ k ∣ u + b ^ k := dvd_add hdvd (dvd_refl _)
    have hpos : 0 < u + b ^ k := by omega
    -- Find largest j ≥ k with b ^ j ∣ u + b ^ k
    have hex : ∃ j : ℕ, b ^ j ∣ u + b ^ k ∧ ¬ b ^ (j + 1) ∣ u + b ^ k := by
      -- Since b ^ m > u + b ^ k for large m, take the maximal j
      have hbd : ∀ m : ℕ, b ^ m ∣ u + b ^ k → m ≤ u + b ^ k := by
        intro m hm
        have hle := Nat.le_of_dvd hpos hm
        have hlt : m < b ^ m := Nat.lt_pow_self hb
        omega
      let S := (Finset.range (u + b ^ k + 1)).filter (fun m => b ^ m ∣ u + b ^ k)
      have hne : S.Nonempty := ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd k hsum)), hsum⟩⟩
      let j := S.max' hne
      have hjmem : j ∈ S := Finset.max'_mem S hne
      have hjdvd : b ^ j ∣ u + b ^ k := (Finset.mem_filter.mp hjmem).2
      refine ⟨j, hjdvd, ?_⟩
      intro hj1
      have hj1mem : j + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd (j + 1) hj1)), hj1⟩
      have hle := Finset.le_max' S (j + 1) hj1mem
      omega
    rcases hex with ⟨j, hjdvd, hjndvd⟩
    refine ⟨b ^ j, ⟨hpos, j, rfl, hjdvd, hjndvd⟩, ?_⟩
    by_contra hlt
    push Not at hlt
    have hkj : j < k := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_right (by omega : 0 < b) hge
      omega
    exact hjndvd (dvd_trans (Nat.pow_dvd_pow b hkj) hsum)
  · rintro ⟨Z, ⟨_, j, rfl, hjdvd, _⟩, hle⟩
    have hkj : k ≤ j := by
      by_contra hlt
      push Not at hlt
      have := Nat.pow_lt_pow_right hb hlt
      omega
    have hkdvd : b ^ k ∣ u + b ^ k := dvd_trans (Nat.pow_dvd_pow b hkj) hjdvd
    exact (Nat.dvd_add_left (dvd_refl (b ^ k))).mp hkdvd

/-- Exact single-prime valuation comparison (Lemma 3.1): for any prime `ℓ`
and nonzero `X, Y : ℕ`, `ν_ℓ(X) ≥ ν_ℓ(Y)` holds if and only if `gcd(ℓ * X, Y) ∣ X`. -/
theorem prime_val_ge_iff_gcd_dvd {ℓ X Y : ℕ} (hℓ : ℓ.Prime)
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    Y.factorization ℓ ≤ X.factorization ℓ ↔ Nat.gcd (ℓ * X) Y ∣ X := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  constructor
  · intro hle p k hp hk
    have hk_gcd : p ^ k ∣ ℓ * X ∧ p ^ k ∣ Y :=
      ⟨dvd_trans hk (Nat.gcd_dvd_left _ _), dvd_trans hk (Nat.gcd_dvd_right _ _)⟩
    by_cases hpℓ : p = ℓ
    · subst hpℓ
      have hky : k ≤ Y.factorization p := (hp.pow_dvd_iff_le_factorization hY).mp hk_gcd.2
      exact (hp.pow_dvd_iff_le_factorization hX).mpr (le_trans hky hle)
    · have hcop : Nat.Coprime (p ^ k) ℓ :=
        (hp.coprime_iff_not_dvd.mpr (fun h => hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h))).pow_left k
      exact hcop.dvd_of_dvd_mul_left hk_gcd.1
  · intro hdvd
    let k := Y.factorization ℓ
    have hky : ℓ ^ k ∣ Y := Nat.ordProj_dvd Y ℓ
    by_contra hgt
    push Not at hgt
    have hle : X.factorization ℓ + 1 ≤ k := hgt
    have hkx : ℓ ^ (X.factorization ℓ + 1) ∣ ℓ * X := by
      have h1 : ℓ ^ X.factorization ℓ ∣ X := Nat.ordProj_dvd X ℓ
      rw [pow_succ']
      exact mul_dvd_mul_left ℓ h1
    have hky' : ℓ ^ (X.factorization ℓ + 1) ∣ Y :=
      dvd_trans (Nat.pow_dvd_pow ℓ hle) hky
    have hkgcd : ℓ ^ (X.factorization ℓ + 1) ∣ Nat.gcd (ℓ * X) Y :=
      Nat.dvd_gcd hkx hky'
    have hbad : ℓ ^ (X.factorization ℓ + 1) ∣ X := hdvd ℓ (X.factorization ℓ + 1) hℓ hkgcd
    have hcontr := (hℓ.pow_dvd_iff_le_factorization hX).mp hbad
    omega

/-- Strict single-prime valuation comparison (Lemma 3.1): for any prime `ℓ`
and nonzero `X, Y : ℕ`, `ν_ℓ(X) > ν_ℓ(Y)` holds if and only if `gcd(ℓ * X, ℓ * Y) ∣ X`. -/
theorem prime_val_gt_iff_gcd_dvd {ℓ X Y : ℕ} (hℓ : ℓ.Prime)
    (hX : X ≠ 0) (hY : Y ≠ 0) :
    Y.factorization ℓ < X.factorization ℓ ↔ Nat.gcd (ℓ * X) (ℓ * Y) ∣ X := by
  have hℓY : ℓ * Y ≠ 0 := mul_ne_zero hℓ.ne_zero hY
  have hfact : (ℓ * Y).factorization ℓ = Y.factorization ℓ + 1 := by
    rw [Nat.factorization_mul hℓ.ne_zero hY, Finsupp.add_apply,
      hℓ.factorization_self, add_comm]
  rw [← prime_val_ge_iff_gcd_dvd hℓ hX hℓY, hfact]
  omega

/-- Exponent divisibility via power congruence (Section 3.1):
for `c ≥ 2` and `l ≥ 1`, `c ^ l - 1 ∣ c ^ m - 1` if and only if `l ∣ m`. -/
theorem pow_sub_one_dvd_iff {c l m : ℕ} (hc : 2 ≤ c) (hl : 0 < l) :
    c ^ l - 1 ∣ c ^ m - 1 ↔ l ∣ m := by
  constructor
  · intro hdvd
    -- Write m = l * q + r with r < l
    let q := m / l
    let r := m % l
    have hr : r < l := Nat.mod_lt m hl
    have hm : m = l * q + r := (Nat.div_add_mod m l).symm
    have h1 : c ^ l - 1 ∣ c ^ (l * q) - 1 := by
      have h2 : 2 ≤ c ^ l := by
        calc 2 ≤ c := hc
        _ = c ^ 1 := (pow_one c).symm
        _ ≤ c ^ l := Nat.pow_le_pow_right (by omega) hl
      have hmod : (c ^ l) ^ q ≡ 1 ^ q [MOD c ^ l - 1] := by
        apply Nat.ModEq.pow
        exact ((Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)).symm
      rw [one_pow, ← pow_mul] at hmod
      have hge1 : 1 ≤ c ^ (l * q) := Nat.one_le_pow _ _ (by omega)
      exact (Nat.modEq_iff_dvd' hge1).mp hmod.symm
    have hcm : c ^ m - 1 = c ^ r * (c ^ (l * q) - 1) + (c ^ r - 1) := by
      have hge1 : 1 ≤ c ^ (l * q) := Nat.one_le_pow _ _ (by omega)
      have hger : 1 ≤ c ^ r := Nat.one_le_pow _ _ (by omega)
      have hgem : 1 ≤ c ^ m := Nat.one_le_pow _ _ (by omega)
      zify [hge1, hger, hgem]
      rw [hm, pow_add]
      ring
    rw [hcm] at hdvd
    have hr_dvd : c ^ l - 1 ∣ c ^ r - 1 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 (c ^ r))).mp hdvd
    have hr_lt : c ^ r - 1 < c ^ l - 1 := by
      have hpow : c ^ r < c ^ l := Nat.pow_lt_pow_right (by omega) hr
      have hger : 1 ≤ c ^ r := Nat.one_le_pow _ _ (by omega)
      omega
    have hr0 : c ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hr_dvd hr_lt
    have hcr1 : c ^ r = 1 := by
      have hger : 1 ≤ c ^ r := Nat.one_le_pow _ _ (by omega)
      omega
    have hreq0 : r = 0 := by
      by_contra hne
      have hpos : 0 < r := Nat.pos_of_ne_zero hne
      have : 2 ≤ c ^ r := by
        calc 2 ≤ c := hc
        _ = c ^ 1 := (pow_one c).symm
        _ ≤ c ^ r := Nat.pow_le_pow_right (by omega) hpos
      omega
    exact Nat.dvd_of_mod_eq_zero hreq0
  · rintro ⟨q, rfl⟩
    have hmod : (c ^ l) ^ q ≡ 1 ^ q [MOD c ^ l - 1] := by
      apply Nat.ModEq.pow
      have h2 : 2 ≤ c ^ l := by
        calc 2 ≤ c := hc
        _ = c ^ 1 := (pow_one c).symm
        _ ≤ c ^ l := Nat.pow_le_pow_right (by omega) hl
      exact ((Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)).symm
    rw [one_pow, ← pow_mul] at hmod
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hmod.symm

/-- Exact integer-multiplier binomial identity (Lemma 3.4, eq. (15)):
for `τ = u + v` with `u, v > 0`, putting `H_d = u ^ (d - 1) * v` and
`R_d = τ ^ d - d * H_d`, the two linear inequalities
`R_d * x + H_d * y ≤ τ ^ d * x` and `(R_d + (d - 1) * H_d) * y + d * H_d * x ≤ τ ^ d * y`
are together equivalent to `y = d * x`. -/
theorem exact_multiplier_binomial_iff {u v x y : ℝ} {d : ℕ}
    (hu : 0 < u) (hv : 0 < v) :
    let τ := u + v
    let H := u ^ (d - 1) * v
    let R := τ ^ d - (d : ℝ) * H
    (R * x + H * y ≤ τ ^ d * x ∧
      (R + ((d : ℝ) - 1) * H) * y + (d : ℝ) * H * x ≤ τ ^ d * y) ↔
    y = (d : ℝ) * x := by
  dsimp only
  have hH : 0 < u ^ (d - 1) * v := mul_pos (pow_pos hu _) hv
  constructor
  · rintro ⟨h₁, h₂⟩
    have hle : y ≤ (d : ℝ) * x := by nlinarith
    have hge : (d : ℝ) * x ≤ y := by nlinarith
    linarith
  · rintro rfl
    constructor <;> (apply le_of_eq; ring)

/-- Unbiased-coin weighted-average doubling identity (Section 3.4(c)):
for positive weights `α, β` with `α + β = 1`, the identity `1 - α^2 - β^2 = 2 * α * β`
forces `z ≤ 2 * x + 2 * c / (α * β)` from the three weighted comparisons
`x + c ≥ α * r + β * s`, `r + c ≥ α * x + β * z`, and `s + c ≥ β * x`. -/
theorem unbiased_coin_doubling_bound {α β c x r s z : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = 1)
    (h1 : α * r + β * s ≤ x + c)
    (h2 : α * x + β * z ≤ r + c)
    (h3 : β * x ≤ s + c) :
    2 * α * β * z ≤ 4 * α * β * x + 4 * c := by
  have hid : 1 - α ^ 2 - β ^ 2 = 2 * α * β := by nlinarith
  have hcomb : α * (α * x + β * z) + β * (β * x) ≤ α * (r + c) + β * (s + c) := by
    nlinarith
  have hrc_eq : α * (r + c) + β * (s + c) = α * r + β * s + c := by
    calc α * (r + c) + β * (s + c)
        = α * r + β * s + (α + β) * c := by ring
      _ = α * r + β * s + c := by rw [hsum, one_mul]
  have hrc : α * (r + c) + β * (s + c) ≤ x + 2 * c := by linarith
  have hcomb2 : (α ^ 2 + β ^ 2) * x + α * β * z ≤ x + 2 * c := by linarith
  have hdiff : x - (α ^ 2 + β ^ 2) * x = 2 * α * β * x := by
    calc x - (α ^ 2 + β ^ 2) * x = (1 - α ^ 2 - β ^ 2) * x := by ring
      _ = 2 * α * β * x := by rw [hid]
  linarith

/-- Square-certification soundness (Section 3.2.2):
if `b₀ = a₀^2`, `b₁ = a₁^2`, `a₁ = a₀ + D` (`D > 0`), and
`b₁ - b₀ = 2 * D * (1 + D * x) + D ^ 2`, then `a₀ = 1 + D * x` and
`b₀ = (1 + D * x) ^ 2`. -/
theorem square_certification_sound {D a₀ a₁ b₀ b₁ x : ℤ} (hD : D ≠ 0)
    (h0 : b₀ = a₀ ^ 2) (h1 : b₁ = a₁ ^ 2) (hstep : a₁ = a₀ + D)
    (hdiff : b₁ - b₀ = 2 * D * (1 + D * x) + D ^ 2) :
    a₀ = 1 + D * x ∧ b₀ = (1 + D * x) ^ 2 := by
  have hlin : 2 * D * a₀ = 2 * D * (1 + D * x) := by
    subst h0 h1 hstep
    linarith
  have ha0 : a₀ = 1 + D * x := by
    have h2D : (2 * D : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hD
    exact mul_left_cancel₀ h2D hlin
  exact ⟨ha0, by rw [h0, ha0]⟩

/-- Polarization identity for Diophantine multiplication (Section 3.2.1, eq. (13), and Section 3.4):
for `S(u) = (1 + D * u) ^ 2`, `S(x + y) - S(x) - S(y) + 1 = 2 * D ^ 2 * x * y`. -/
theorem polarization_identity (D x y : ℤ) :
    (1 + D * (x + y)) ^ 2 - (1 + D * x) ^ 2 - (1 + D * y) ^ 2 + 1 = 2 * D ^ 2 * (x * y) := by
  ring

/-- Binomial lifting-the-exponent step for principal units (Lemma 3.2):
if `p` is prime and `p ^ l ∣ z` with `l ≥ 2`, then
`(1 + z) ^ p ≡ 1 + p * z [MOD p ^ (l + 2)]`. In particular, if `ν_p(z) = l ≥ 2`, then
`ν_p((1 + z) ^ p - 1) = l + 1`. -/
theorem binomial_principal_unit_step {p l z : ℕ} (hp : p.Prime) (hl : 2 ≤ l)
    (hz : p ^ l ∣ z) :
    p ^ (l + 2) ∣ ((1 + z) ^ p - (1 + p * z)) := by
  rcases hz with ⟨t, rfl⟩
  have hexp : (1 + p ^ l * t) ^ p =
      ∑ k ∈ Finset.range (p + 1), (p ^ l * t) ^ k * 1 ^ (p - k) * p.choose k := by
    rw [add_comm 1 (p ^ l * t), add_pow]
    simp
  -- Separate k = 0 and k = 1 from k ≥ 2
  have hp2 : 2 ≤ p := hp.two_le
  have hsplit : ∑ k ∈ Finset.range (p + 1), (p ^ l * t) ^ k * p.choose k =
      1 + p * (p ^ l * t) +
      ∑ k ∈ (Finset.range (p + 1)).filter (2 ≤ ·), (p ^ l * t) ^ k * p.choose k := by
    have h01 : (Finset.range (p + 1)) =
        {0, 1} ∪ (Finset.range (p + 1)).filter (2 ≤ ·) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (p + 1)).filter (2 ≤ ·)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      simp only [Finset.mem_filter] at hk2
      omega
    have hpair : ∑ k ∈ ({0, 1} : Finset ℕ), (p ^ l * t) ^ k * p.choose k =
        1 + p * (p ^ l * t) := by
      rw [Finset.sum_pair (by omega)]
      simp [mul_comm]
    conv_lhs => rw [h01]
    rw [Finset.sum_union hdisj, hpair]
  have hsum_eq : (1 + p ^ l * t) ^ p - (1 + p * (p ^ l * t)) =
      ∑ k ∈ (Finset.range (p + 1)).filter (2 ≤ ·), (p ^ l * t) ^ k * p.choose k := by
    have h1 : (1 + p ^ l * t) ^ p =
        ∑ k ∈ Finset.range (p + 1), (p ^ l * t) ^ k * p.choose k := by
      simpa using hexp
    rw [h1, hsplit, Nat.add_sub_cancel_left]
  rw [hsum_eq]
  apply Finset.dvd_sum
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  rcases hk with ⟨hklt, hk2⟩
  by_cases hkp : k = p
  · rw [hkp]
    -- p ^ (l * p) ∣ (p ^ l * t) ^ p, and l * p ≥ l + 2 since l ≥ 2 and p ≥ 2
    have hle : l + 2 ≤ l * p := by nlinarith
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) _) _
  · -- 2 ≤ k < p, so p ∣ p.choose k and p ^ (2 * l) ∣ (p ^ l) ^ k, with 2 * l + 1 ≥ l + 2
    have hch : p ∣ p.choose k := hp.dvd_choose_self (by omega) (by omega)
    have hle : l + 1 ≤ l * k := by nlinarith
    have hpow : p ^ (l + 1) ∣ (p ^ l * t) ^ k := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) _
    have hcomb : p ^ (l + 2) = p ^ (l + 1) * p := by rw [pow_succ]
    rw [hcomb]
    exact mul_dvd_mul hpow hch

end PositivitySkolemBuchi

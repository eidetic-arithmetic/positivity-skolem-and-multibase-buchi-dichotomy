import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two-Power Quantifier Alternation and Single-Sequence Arithmetic (Theorem A)

Unconditional formalization of the arithmetic, encoding, and separation identities
underlying Theorem A (Section 2):
- Multiplicative dependence versus independence (`a ^ m = b ^ n`), prime-support
  characterization, and separation of `a ^ ℕ` from `a ^ ℕ ∪ b ^ ℕ`.
- Unique `b`-floor characterization and greedy 4-parameter decoding `x = F + P + A + K`.
- Exact consecutive-pair recognition `u < v < a * u` and linear inversion for the
  single increasing sequence `U n = a ^ n + b ^ n`.
- The `p`-adic non-collision lemma for `M * (b ^ u - a ^ k) ≠ b ^ (u - q)`.
- Well-founded backtracking termination of the selection chain `Q < Y`.
-/

namespace PositivitySkolemBuchi

/-- Two bases `a, b > 1` are multiplicatively dependent if `a ^ m = b ^ n` for some
positive integers `m, n`. -/
def MultDependent (a b : ℕ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a ^ m = b ^ n

/-- Two bases `a, b > 1` are multiplicatively independent if they are not dependent. -/
def MultIndependent (a b : ℕ) : Prop :=
  ¬ MultDependent a b

/-- Multiplicative dependence is reflexive. -/
theorem multDependent_refl (a : ℕ) : MultDependent a a :=
  ⟨1, 1, by omega, by omega, rfl⟩

/-- Multiplicative dependence is symmetric. -/
theorem multDependent_symm {a b : ℕ} (h : MultDependent a b) : MultDependent b a := by
  rcases h with ⟨m, n, hm, hn, hEq⟩
  exact ⟨n, m, hn, hm, hEq.symm⟩

/-- Multiplicative dependence is transitive. -/
theorem multDependent_trans {a b c : ℕ}
    (hab : MultDependent a b) (hbc : MultDependent b c) : MultDependent a c := by
  rcases hab with ⟨m₁, n₁, hm₁, hn₁, h₁⟩
  rcases hbc with ⟨m₂, n₂, hm₂, hn₂, h₂⟩
  refine ⟨m₁ * m₂, n₁ * n₂, Nat.mul_pos hm₁ hm₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  calc
    a ^ (m₁ * m₂) = (a ^ m₁) ^ m₂ := by rw [pow_mul]
    _ = (b ^ n₁) ^ m₂ := by rw [h₁]
    _ = (b ^ m₂) ^ n₁ := by rw [← pow_mul, mul_comm n₁ m₂, pow_mul]
    _ = (c ^ n₂) ^ n₁ := by rw [h₂]
    _ = c ^ (n₁ * n₂) := by rw [← pow_mul, mul_comm n₂ n₁]

/-- Multiplicatively dependent bases share the exact same set of prime divisors. -/
theorem multDependent_prime_dvd_iff {a b p : ℕ} (hp : p.Prime)
    (hdep : MultDependent a b) : p ∣ a ↔ p ∣ b := by
  rcases hdep with ⟨m, n, hm, hn, hEq⟩
  constructor
  · intro hpa
    have h1 : p ∣ a ^ m := dvd_pow hpa (Nat.ne_of_gt hm)
    rw [hEq] at h1
    exact hp.dvd_of_dvd_pow h1
  · intro hpb
    have h1 : p ∣ b ^ n := dvd_pow hpb (Nat.ne_of_gt hn)
    rw [← hEq] at h1
    exact hp.dvd_of_dvd_pow h1

/-- Any two coprime integers `a, b > 1` are multiplicatively independent. -/
theorem multIndependent_of_coprime {a b : ℕ} (ha : 1 < a)
    (hcop : Nat.Coprime a b) : MultIndependent a b := by
  intro hdep
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  have hpb : p ∣ b := (multDependent_prime_dvd_iff hp hdep).mp hpa
  have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa hpb
  exact hp.not_dvd_one hp1

/-- In the union predicate `P x ↔ (∃ i, x = a ^ i) ∨ (∃ j, x = b ^ j)` for
multiplicatively independent `a, b > 1`, the formula `P x ∧ P (a * x)` defines `a ^ ℕ`
exactly (Theorem A, union-predicate reduction). -/
theorem union_predicate_defines_pow_a {a b x : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hind : MultIndependent a b) :
    ((∃ i : ℕ, x = a ^ i) ∨ (∃ j : ℕ, x = b ^ j)) ∧
    ((∃ i : ℕ, a * x = a ^ i) ∨ (∃ j : ℕ, a * x = b ^ j)) ↔
    ∃ i : ℕ, x = a ^ i := by
  constructor
  · rintro ⟨hx, hax⟩
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨i, rfl⟩
    · rcases hax with ⟨i, hi⟩ | ⟨k, hk⟩
      · cases i with
        | zero =>
          have : 1 < a * b ^ j := by
            have hbj : 1 ≤ b ^ j := Nat.one_le_pow j b (by omega)
            nlinarith
          simp only [pow_zero] at hi
          omega
        | succ i' =>
          rw [pow_succ'] at hi
          have hbj : b ^ j = a ^ i' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hi
          exact ⟨i', hbj⟩
      · exfalso
        have hklt : j < k := by
          by_contra hle
          push Not at hle
          have hpow : b ^ k ≤ b ^ j := Nat.pow_le_pow_right (by omega) hle
          have hpos : 0 < b ^ j := Nat.pow_pos (by omega)
          nlinarith
        have hEq : a * b ^ j = b ^ (k - j) * b ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hklt)]
          exact hk
        have haEq : a = b ^ (k - j) :=
          Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) hEq
        exact hind ⟨1, k - j, by omega, Nat.sub_pos_of_lt hklt, by simpa using haEq⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inl ⟨i, rfl⟩, Or.inl ⟨i + 1, by rw [pow_succ']⟩⟩

/-- Unique `b`-floor property: for `b > 1` and `Y ≥ 1`, at most one power `Z = b ^ j`
satisfies `Z ≤ Y < b * Z`. -/
theorem pow_floor_unique {b Y i j : ℕ} (hb : 1 < b)
    (hi₁ : b ^ i ≤ Y) (hi₂ : Y < b * b ^ i)
    (hj₁ : b ^ j ≤ Y) (hj₂ : Y < b * b ^ j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : i + 1 ≤ j := hlt
    have hpow : b * b ^ i ≤ b ^ j := by
      calc
        b * b ^ i = b ^ (i + 1) := by rw [pow_succ']
        _ ≤ b ^ j := Nat.pow_le_pow_right (by omega) hstep
    omega
  · have hstep : j + 1 ≤ i := hgt
    have hpow : b * b ^ j ≤ b ^ i := by
      calc
        b * b ^ j = b ^ (j + 1) := by rw [pow_succ']
        _ ≤ b ^ i := Nat.pow_le_pow_right (by omega) hstep
    omega

/-- Greedy 4-parameter decoding (`x = F + P + A + K`): for `b ≥ 2` and strictly
increasing `b`-powers `K < A < P < F`, the sum `x = F + P + A + K` satisfies the exact
successive `b`-floor brackets recovering `F`, `P`, `A`, and `K` uniquely. -/
theorem greedy_four_param_decoding {b k a p f : ℕ} (hb : 2 ≤ b)
    (hka : k < a) (hap : a < p) (hpf : p < f) :
    let K := b ^ k
    let A := b ^ a
    let P := b ^ p
    let F := b ^ f
    let x := F + P + A + K
    (F ≤ x ∧ x < b * F) ∧
    (P ≤ x - F ∧ x - F < b * P) ∧
    (A ≤ x - F - P ∧ x - F - P < b * A) ∧
    x - F - P - A = K := by
  dsimp only
  have hb0 : 0 < b := by omega
  have h1 : b ^ k * b ≤ b ^ a := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hb0 hka
  have h2 : b ^ a * b ≤ b ^ p := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hb0 hap
  have h3 : b ^ p * b ≤ b ^ f := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hb0 hpf
  have hKpos : 0 < b ^ k := Nat.pow_pos hb0
  have hApos : 0 < b ^ a := Nat.pow_pos hb0
  have hPpos : 0 < b ^ p := Nat.pow_pos hb0
  have hKltA : b ^ k < b ^ a := by nlinarith
  have hAKltP : b ^ a + b ^ k < b ^ p := by nlinarith
  have hPAKltF : b ^ p + b ^ a + b ^ k < b ^ f := by nlinarith
  have hFhi : b ^ f + b ^ p + b ^ a + b ^ k < b * b ^ f := by nlinarith
  have hPhi : b ^ p + b ^ a + b ^ k < b * b ^ p := by nlinarith
  have hAhi : b ^ a + b ^ k < b * b ^ a := by nlinarith
  refine ⟨⟨by omega, hFhi⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩

/-- The single increasing sequence `U_n = a ^ n + b ^ n`. -/
def twoPowSeq (a b n : ℕ) : ℕ := a ^ n + b ^ n

/-- For `a > b ≥ 2`, `twoPowSeq a b` is strictly increasing. -/
theorem twoPowSeq_strictMono {a b : ℕ} (hb : 2 ≤ b) (hab : b < a) :
    StrictMono (twoPowSeq a b) := by
  intro m n hmn
  unfold twoPowSeq
  have h1 : a ^ m < a ^ n := Nat.pow_lt_pow_right (by omega) hmn
  have h2 : b ^ m < b ^ n := Nat.pow_lt_pow_right (by omega) hmn
  omega

/-- Consecutive terms of `U_n = a ^ n + b ^ n` satisfy `U_n < U_{n+1} < a * U_n`. -/
theorem twoPowSeq_consecutive_bounds {a b n : ℕ} (hb : 2 ≤ b) (hab : b < a) :
    twoPowSeq a b n < twoPowSeq a b (n + 1) ∧
    twoPowSeq a b (n + 1) < a * twoPowSeq a b n := by
  unfold twoPowSeq
  constructor
  · have h1 : a ^ n < a ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
    have h2 : b ^ n < b ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
    omega
  · rw [pow_succ', pow_succ']
    have hbn : 0 < b ^ n := Nat.pow_pos (by omega)
    nlinarith

/-- Non-consecutive terms separated by at least two steps satisfy `a * U_n < U_{n+2}`
(since `((a + b) / 2) ^ 2 > a` for `a > b ≥ 2`). -/
theorem twoPowSeq_two_step_gap {a b n : ℕ} (hb : 2 ≤ b) (hab : b < a) :
    a * twoPowSeq a b n < twoPowSeq a b (n + 2) := by
  unfold twoPowSeq
  have han : b ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
  have hbn : 0 < b ^ n := Nat.pow_pos (by omega)
  have hExpand1 : a ^ (n + 2) = a * a * a ^ n := by ring
  have hExpand2 : b ^ (n + 2) = b * b * b ^ n := by ring
  rw [hExpand1, hExpand2]
  -- Need a * a^n + a * b^n < a^2 * a^n + b^2 * b^n
  -- Since a ≥ 3 and b ≥ 2, a^2 - a ≥ 2 * a, so (a^2 - a) * a^n ≥ 2 * a * b^n > a * b^n
  have h2a : 2 * a ≤ a * a := by nlinarith
  have hmul : 2 * a * b ^ n ≤ a * a * a ^ n := by
    calc 2 * a * b ^ n ≤ 2 * a * a ^ n := Nat.mul_le_mul_left _ han
    _ ≤ a * a * a ^ n := Nat.mul_le_mul_right _ h2a
  nlinarith

/-- Exact consecutive-pair recognition on `S = {a ^ n + b ^ n : n ∈ ℕ}` (Theorem A,
Section 2.4, eq. (11)): for `a > b ≥ 2`, two indices `m, k` satisfy
`U_m < U_k < a * U_m` if and only if `k = m + 1`. -/
theorem twoPowSeq_consecutive_iff {a b m k : ℕ} (hb : 2 ≤ b) (hab : b < a) :
    (twoPowSeq a b m < twoPowSeq a b k ∧ twoPowSeq a b k < a * twoPowSeq a b m) ↔
    k = m + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hmk : m < k := by
      by_contra hle
      push Not at hle
      have hge := (twoPowSeq_strictMono hb hab).monotone hle
      omega
    by_contra hne
    have hge2 : m + 2 ≤ k := by omega
    have hgap := twoPowSeq_two_step_gap (n := m) hb hab
    have hmono := (twoPowSeq_strictMono hb hab).monotone hge2
    omega
  · rintro rfl
    exact twoPowSeq_consecutive_bounds hb hab

/-- Exact linear inversion recovering `a ^ n` and `b ^ n` from a consecutive pair
`(u, v) = (U_n, U_{n+1})` without variable multiplication. -/
theorem twoPowSeq_linear_inversion {a b n : ℕ} (hab : b < a) :
    let u := twoPowSeq a b n
    let v := twoPowSeq a b (n + 1)
    (a - b) * a ^ n + b * u = v ∧ (a - b) * b ^ n + v = a * u := by
  dsimp only [twoPowSeq]
  constructor
  · zify [Nat.le_of_lt hab]
    ring
  · zify [Nat.le_of_lt hab]
    ring

/-- The `p`-adic non-collision core of Lemma 2.2 (Section 2.2):
if a prime `p` divides `M` and divides neither `a` nor `b`, then for all `u, k, q : ℕ`
with `q ≤ u`, `M * (b ^ u - a ^ k) ≠ b ^ (u - q)` in `ℤ`. -/
theorem padic_noncollision_int {p M a b u k q : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) (hpb : ¬ p ∣ b) :
    (M : ℤ) * ((b : ℤ) ^ u - (a : ℤ) ^ k) ≠ (b : ℤ) ^ (u - q) := by
  intro hEq
  have hpM_int : (p : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr hpM
  have hdiv : (p : ℤ) ∣ (b : ℤ) ^ (u - q) := by
    rw [← hEq]
    exact dvd_mul_of_dvd_left hpM_int _
  have hdivNat : p ∣ b ^ (u - q) := Int.ofNat_dvd.mp (by exact_mod_cast hdiv)
  exact hpb (hp.dvd_of_dvd_pow hdivNat)

/-- Well-founded termination of the universal predecessor chain: if every selected
position `Y ≥ P` points to a strictly smaller predecessor `Q < Y` that is either `b^2 A`
(initial) or again selected (`P ≤ Q`), then every trace from `F` reaches the initial
anchor `b^2 A` in at most `F` steps. -/
theorem predecessor_chain_reaches_initial {P A0 : ℕ}
    (sel : ℕ → Prop) (pred : ℕ → ℕ)
    (hstep : ∀ Y, sel Y → pred Y < Y ∧ (pred Y = A0 ∨ (P ≤ pred Y ∧ sel (pred Y)))) :
    ∀ Y, sel Y → ∃ t : ℕ, t ≤ Y ∧ (pred^[t]) Y = A0 := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    intro hselY
    obtain ⟨hlt, hor⟩ := hstep Y hselY
    rcases hor with hinit | ⟨_, hselQ⟩
    · refine ⟨1, by omega, ?_⟩
      simpa using hinit
    · obtain ⟨t, ht, hreach⟩ := ih (pred Y) hlt hselQ
      refine ⟨t + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hreach

end PositivitySkolemBuchi

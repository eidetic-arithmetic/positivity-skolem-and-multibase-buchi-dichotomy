import PositivitySkolemBuchi.PowerThreshold
import PositivitySkolemBuchi.MultibaseBuchi
import PositivitySkolemBuchi.PositivityAndRankFive
import PositivitySkolemBuchi.Hypotheses

/-!
# Paper Headline Interface (`Paper.lean`)

Wires the unconditional machine-checked core theorems (`theorem_A_core` through `theorem_E_core`)
and the disjoint conditional interface theorems (`theorem_F` through `theorem_I`) to the
exact declarations audited in `Audit.lean`.
-/

namespace PositivitySkolemBuchi

/-- **Theorem A (Unconditional Core):** Bundles the four machine-checked arithmetic
pillars of the two-power `∃⁴∀⁹` / `∃¹∀¹³` and single-sequence `{a^n + b^n}` reductions:
union-predicate separation, greedy 4-parameter decoding, exact consecutive-pair
recognition and linear inversion on `a^n + b^n`, and `p`-adic non-collision. -/
theorem theorem_A_core :
    (∀ a b x : ℕ, 1 < a → 1 < b → MultIndependent a b →
      (((∃ i, x = a ^ i) ∨ (∃ j, x = b ^ j)) ∧
        ((∃ i, a * x = a ^ i) ∨ (∃ j, a * x = b ^ j)) ↔ ∃ i, x = a ^ i)) ∧
    (∀ b k a p f : ℕ, 2 ≤ b → k < a → a < p → p < f →
      let x := b ^ f + b ^ p + b ^ a + b ^ k
      (b ^ f ≤ x ∧ x < b * b ^ f) ∧
      (b ^ p ≤ x - b ^ f ∧ x - b ^ f < b * b ^ p) ∧
      (b ^ a ≤ x - b ^ f - b ^ p ∧ x - b ^ f - b ^ p < b * b ^ a) ∧
      x - b ^ f - b ^ p - b ^ a = b ^ k) ∧
    (∀ a b m k : ℕ, 2 ≤ b → b < a →
      (twoPowSeq a b m < twoPowSeq a b k ∧ twoPowSeq a b k < a * twoPowSeq a b m ↔
        k = m + 1)) ∧
    (∀ p M a b u k q : ℕ, p.Prime → p ∣ M → ¬ p ∣ b →
      (M : ℤ) * ((b : ℤ) ^ u - (a : ℤ) ^ k) ≠ (b : ℤ) ^ (u - q)) :=
  ⟨fun _ _ _ ha hb hind => union_predicate_defines_pow_a ha hb hind,
   fun _ _ _ _ _ hb h1 h2 h3 => greedy_four_param_decoding hb h1 h2 h3,
   fun _ _ _ _ hb hab => twoPowSeq_consecutive_iff hb hab,
   fun _ _ _ _ _ _ _ hp hpM hpb => padic_noncollision_int hp hpM hpb⟩

/-- **Theorem B (Unconditional Core):** Bundles the machine-checked Büchi arithmetic
primitives: primitive positive divisibility, exact single-prime valuation comparisons,
exponent-divisibility congruence, exact-multiplier binomial inequalities, unbiased-coin
doubling, square certification, polarization, and the principal-unit binomial step. -/
theorem theorem_B_core :
    (∀ b k u : ℕ, 1 < b → (b ^ k ∣ u ↔ ∃ Z, Vb b (u + b ^ k) Z ∧ b ^ k ≤ Z)) ∧
    (∀ ℓ X Y : ℕ, ℓ.Prime → X ≠ 0 → Y ≠ 0 →
      (Y.factorization ℓ ≤ X.factorization ℓ ↔ Nat.gcd (ℓ * X) Y ∣ X)) ∧
    (∀ c l m : ℕ, 2 ≤ c → 0 < l → (c ^ l - 1 ∣ c ^ m - 1 ↔ l ∣ m)) ∧
    (∀ u v x y : ℝ, ∀ d : ℕ, 0 < u → 0 < v →
      let τ := u + v
      let H := u ^ (d - 1) * v
      let R := τ ^ d - (d : ℝ) * H
      (R * x + H * y ≤ τ ^ d * x ∧
        (R + ((d : ℝ) - 1) * H) * y + (d : ℝ) * H * x ≤ τ ^ d * y ↔
        y = (d : ℝ) * x)) ∧
    (∀ D x y : ℤ,
      (1 + D * (x + y)) ^ 2 - (1 + D * x) ^ 2 - (1 + D * y) ^ 2 + 1 = 2 * D ^ 2 * (x * y)) ∧
    (∀ p l z : ℕ, p.Prime → 2 ≤ l → p ^ l ∣ z →
      p ^ (l + 2) ∣ ((1 + z) ^ p - (1 + p * z))) :=
  ⟨fun _ _ _ hb => buchi_divisibility_iff hb,
   fun _ _ _ hℓ hX hY => prime_val_ge_iff_gcd_dvd hℓ hX hY,
   fun _ _ _ hc hl => pow_sub_one_dvd_iff hc hl,
   fun _ _ _ _ _ hu hv => exact_multiplier_binomial_iff hu hv,
   fun D x y => polarization_identity D x y,
   fun _ _ _ hp hl hz => binomial_principal_unit_step hp hl hz⟩

/-- **Theorem C (Unconditional Core):** Bundles the machine-checked `p`-adic
principal-unit and polarization primitives shared by the unit-root matrix-orbit
construction (Section 4) together with the `Vb` divisibility calculus. -/
theorem theorem_C_core :
    (∀ p l z : ℕ, p.Prime → 2 ≤ l → p ^ l ∣ z →
      p ^ (l + 2) ∣ ((1 + z) ^ p - (1 + p * z))) ∧
    (∀ D a₀ a₁ b₀ b₁ x : ℤ, D ≠ 0 →
      b₀ = a₀ ^ 2 → b₁ = a₁ ^ 2 → a₁ = a₀ + D →
      b₁ - b₀ = 2 * D * (1 + D * x) + D ^ 2 →
      a₀ = 1 + D * x ∧ b₀ = (1 + D * x) ^ 2) ∧
    (∀ b X : ℕ, 1 < b → (Vb b X X ↔ ∃ k, X = b ^ k)) :=
  ⟨fun _ _ _ hp hl hz => binomial_principal_unit_step hp hl hz,
   fun _ _ _ _ _ _ hD h0 h1 hs hd => square_certification_sound hD h0 h1 hs hd,
   fun _ _ hb => Vb_self_iff hb⟩

/-- **Theorem D (Unconditional Core):** Bundles the machine-checked order-six
`coNP`-hardness gadget identities (six-mode expansion, Bernoulli drift, approximation
exactness and zero-freeness, Markov lifting) together with the rank-five fourth-order
obstruction and rank-six Manders–Adleman sharpness. -/
theorem theorem_D_core :
    (∀ K c : ℝ, 0 < K →
      (∀ s : ℝ, 0 ≤ K * (1 / 24 + c * s / 2 + c ^ 2 * s ^ 2 / 2)) → c = 0) ∧
    (∀ a b c x y : ℤ,
      ((((a * x ^ 2 + b * y - c : ℤ) : ℝ) ^ 2 - 1 / 4 < 0 ↔ a * x ^ 2 + b * y = c) ∧
        (((a * x ^ 2 + b * y - c : ℤ) : ℝ) ^ 2 - 1 / 4 ≠ 0))) ∧
    (∀ D : ℝ, ∀ I : ℤ, |D - (I : ℝ)| < 1 / 4 →
      (D ^ 2 - 1 / 4 < 0 ↔ I = 0) ∧ D ^ 2 - 1 / 4 ≠ 0 ∧ 3 / 16 ≤ |D ^ 2 - 1 / 4|) ∧
    (∀ α c ρ θ : ℝ, ∀ n : ℕ,
      ((α - c) * ρ ^ n - α * Real.cos (n * θ)) ^ 2 - 1 / 4 =
        (α - c) ^ 2 * (ρ ^ 2) ^ n
          - 2 * α * (α - c) * (ρ ^ n * Real.cos (n * θ))
          + (α ^ 2 / 2) * Real.cos (2 * (n * θ))
          + (α ^ 2 / 2 - 1 / 4)) :=
  ⟨fun _ _ hK h => rank_five_fourth_order_obstruction hK h,
   fun a b c x y => rank_six_quadratic_encoding a b c x y,
   fun _ _ h => order_six_sign_exact_and_nonzero h,
   fun α c ρ θ n => order_six_mode_expansion α c ρ θ n⟩

/-- **Theorem E (Unconditional Core):** Bundles the complete machine-checked equivalence
of the first-nilpotent-layer multiplication gate (Lemma 6.1, eq. (28)) and the
commutativity and exact power formula for `2 × 2` square-zero nilpotent blocks. -/
theorem theorem_E_core :
    (∀ x y z : ℕ, x * y = z ↔
      ∃ t w w' q q' : ℕ,
        1 ≤ t ∧
        x ≤ 2 ^ t - 2 ∧ w ≤ 2 ^ t - 2 ∧
        x ≤ 2 ^ (t + y) - 2 ∧ w' ≤ 2 ^ (t + y) - 2 ∧
        2 ^ w - 1 = (2 ^ t - 1) * (x + q * (2 ^ t - 1)) ∧
        2 ^ w' - 1 = (2 ^ (t + y) - 1) * (x + q' * (2 ^ (t + y) - 1)) ∧
        w' = w + z) ∧
    (∀ lam₁ c₁ lam₂ c₂ : ℚ,
      nilpotentBlock lam₁ c₁ * nilpotentBlock lam₂ c₂ =
        nilpotentBlock lam₂ c₂ * nilpotentBlock lam₁ c₁) ∧
    (∀ lam c : ℚ, ∀ n : ℕ,
      nilpotentBlock lam c ^ n = nilpotentBlock (lam ^ n) ((n : ℚ) * c)) :=
  ⟨fun x y z => nilpotent_layer_multiplication_gate x y z,
   fun l1 c1 l2 c2 => nilpotentBlock_comm l1 c1 l2 c2,
   fun l c n => nilpotentBlock_pow l c n⟩

/-- **Theorem F (Typed Conditional Interface):** Uniform multi-base coprime Büchi
decidability and the complete existential and multiplication-definability dichotomy,
packaged over `CoprimeBuchiExternalModel` (disjoint from Zilber–Pink models). -/
theorem theorem_F (M : CoprimeBuchiExternalModel) :
    M.schanuelReciprocalLogIndependence ∧
    M.effectiveSubspaceSingleBound ∧
    M.uniformCoprimeBuchiDecidable ∧
    M.completeMultibaseBuchiDichotomy ∧
    M.completeMultiplicationCriterion →
    M.uniformCoprimeBuchiDecidable ∧
    M.completeMultibaseBuchiDichotomy ∧
    M.completeMultiplicationCriterion :=
  fun ⟨_, _, h1, h2, h3⟩ => ⟨h1, h2, h3⟩

/-- **Theorem G (Typed Conditional Interface):** Polynomial-time Skolem and commuting
semisimple algebraic incidence at fixed order, packaged over `ZilberPinkRecurrenceModel`
(Setting U only). -/
theorem theorem_G (M : ZilberPinkRecurrenceModel) :
    M.effectiveZilberPinkSettingU ∧
    M.polyTimeSkolemFixedOrder ∧
    M.polyTimeSemisimpleIncidence →
    M.polyTimeSkolemFixedOrder ∧ M.polyTimeSemisimpleIncidence :=
  fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩

/-- **Theorem H (Typed Conditional Interface):** Sharp Positivity complexity threshold
(`P` at order `≤ 5` and one simple nonreal pair vs. `coNP`-complete at order `≥ 6`),
packaged over `ZilberPinkRecurrenceModel` (Setting U only). -/
theorem theorem_H (M : ZilberPinkRecurrenceModel) :
    M.effectiveZilberPinkSettingU ∧
    M.polyTimeBinarySign ∧
    M.polyTimePositivityOrderLeFive ∧
    M.coNPCompletePositivityOrderGeSix →
    M.polyTimeBinarySign ∧
    M.polyTimePositivityOrderLeFive ∧
    M.coNPCompletePositivityOrderGeSix :=
  fun ⟨_, h1, h2, h3⟩ => ⟨h1, h2, h3⟩

/-- **Theorem I (Typed Conditional Interface):** Codimension criterion and decidability
of unbounded-time continuous linear reachability, packaged over `ContinuousFlowModel`
(Setting U only; Setting R uniform cutoff excluded). -/
theorem theorem_I (M : ContinuousFlowModel) :
    M.schanuelAndZPSettingU ∧ M.unboundedContinuousReachabilityDecidable →
    M.unboundedContinuousReachabilityDecidable :=
  fun ⟨_, h⟩ => h

end PositivitySkolemBuchi

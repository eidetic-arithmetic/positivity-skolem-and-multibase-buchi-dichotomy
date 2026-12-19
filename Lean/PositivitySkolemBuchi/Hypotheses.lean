/-!
# Typed External-Hypothesis Interfaces (Conditional Theorems F–I)

Cleanly separates the external non-classical inputs used by the conditional theorems
(Theorems F–I) from the unconditional classical core (Theorems A–E), with zero custom
`axiom` declarations:
- `CoprimeBuchiExternalModel`: packages OpenAI's Schanuel theorem (`1 / log b` linear
  independence) and Effective Subspace Theorem used for uniform decidability of
  existential Büchi arithmetic in arbitrary finite sets of pairwise coprime bases
  (Theorem F).
- `ZilberPinkRecurrenceModel`: packages OpenAI's Effective Zilber–Pink Theorem
  7.6(i)–(ii) in Setting U (via polylogarithmic division-point separation and polynomial
  Mordell–Lang small witnesses) used for polynomial-time Skolem, commuting semisimple
  incidence, binary sign evaluation, and the order-`≤ 5` vs. order-`≥ 6` Positivity
  complexity dichotomy (Theorems G and H).
- `ContinuousFlowModel`: packages OpenAI's Schanuel Theorem 1.1 and Effective
  Zilber–Pink Theorem 7.6(ii) in Setting U (no Setting R proof-search input) used for
  codimension-two exclusion and decidability of unbounded-time continuous linear
  reachability (Theorem I).

Each structure carries the paper's conditional theorem conclusions as explicit `Prop`
fields so that `Paper.lean` records the exact dependency partition honestly without
claiming a machine-checked proof of those deep analytic or algebraic-geometric steps.
-/

namespace PositivitySkolemBuchi

/-- External-input interface for Theorem F (uniform multi-base coprime Büchi
decidability and the complete existential dichotomy). -/
structure CoprimeBuchiExternalModel where
  /-- OpenAI Schanuel input: `ℚ`-linear independence of `1 / log b` for pairwise coprime
  bases `b ≥ 2` (supplying simultaneous Kronecker scaling). -/
  schanuelReciprocalLogIndependence : Prop
  /-- OpenAI Effective Subspace Theorem (single-bound hyperplane form). -/
  effectiveSubspaceSingleBound : Prop
  /-- Theorem F(i): uniform decidability of existential Büchi arithmetic for arbitrary
  finite sets of pairwise coprime bases (and additional pure power predicates coprime to
  the valuation bases). -/
  uniformCoprimeBuchiDecidable : Prop
  /-- Theorem F(ii): complete existential dichotomy for arbitrary finite base sets `ℬ`
  (decidable iff prime-sharing pairs are multiplicatively dependent). -/
  completeMultibaseBuchiDichotomy : Prop
  /-- Theorem F(iii): complete ordinary-multiplication definability criterion for
  arbitrary finite base sets `ℬ`. -/
  completeMultiplicationCriterion : Prop

/-- External-input interface for Theorems G and H (polynomial-time Skolem, commuting
semisimple incidence, and the sharp Positivity threshold between orders 5 and 6). -/
structure ZilberPinkRecurrenceModel where
  /-- OpenAI Effective Zilber–Pink Theorem 7.6(i)–(ii) in Setting U (polylogarithmic
  division-point separation and polynomial small witnesses for Mordell–Lang on tori). -/
  effectiveZilberPinkSettingU : Prop
  /-- Theorem G(i): deterministic polynomial-time computation of the complete zero set
  of a rational linear recurrence at every fixed order. -/
  polyTimeSkolemFixedOrder : Prop
  /-- Theorem G(ii): deterministic polynomial-time algebraic incidence for commuting
  semisimple rational matrices in fixed dimension and generator count. -/
  polyTimeSemisimpleIncidence : Prop
  /-- Theorem H(i): deterministic polynomial-time binary sign evaluation at fixed order
  with arbitrary characteristic-root multiplicities. -/
  polyTimeBinarySign : Prop
  /-- Theorem H(ii): deterministic polynomial-time Positivity and Strict Positivity for
  real algebraic recurrences of order `≤ 5` (arbitrary multiplicities), arbitrary order
  with at most one simple nonreal conjugate pair, and stationary thresholds on `≤ 6`
  Markov states. -/
  polyTimePositivityOrderLeFive : Prop
  /-- Theorem H(iii): `coNP`-completeness of Positivity and Strict Positivity on simple
  integer recurrences at every fixed order `d ≥ 6` (and `≥ 7`-state doubly stochastic
  return probabilities). -/
  coNPCompletePositivityOrderGeSix : Prop

/-- External-input interface for Theorem I (codimension criterion and decidability of
unbounded-time continuous linear reachability, Setting U only). -/
structure ContinuousFlowModel where
  /-- OpenAI Schanuel Theorem 1.1 and Effective Zilber–Pink Theorem 7.6(ii) in
  Setting U (codimension-two exclusion `dist(z(t), Z) > exp(-(2 + log t)^C)`). -/
  schanuelAndZPSettingU : Prop
  /-- Theorem I: for diagonalizable real algebraic `A` and semialgebraic target `Y`,
  unbounded-time hits occur (with bounded gaps) iff the effectively computable
  limiting target `L ⊂ 𝕋^d` satisfies `dim L ≥ d - 1`; hence unbounded-time continuous
  linear reachability is decidable. -/
  unboundedContinuousReachabilityDecidable : Prop

end PositivitySkolemBuchi

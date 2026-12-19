# Proof Audit: Positivity, Skolem, Two-Power Quantifier Alternation, and the Multi-Base Büchi Dichotomy

All section, theorem, proposition, lemma, equation, and remark numbers below refer to the compiled standalone manuscript `Positivity-Skolem-and-Multibase-Buchi-Dichotomy.pdf` (48 pages).

- **[C]** Cited external result: classical published mathematics cited in the bibliography (`[BacikOuaknineWorrell2025]`–`[Villemaire1992]`), together with three explicitly isolated December 2026 OpenAI preprints used **only in Part II (Theorems F–I)**:
  1. `[OpenAISchanuel2026]` OpenAI, *Schanuel's conjecture*, Theorem 1.1 (December 11, 2026);
  2. `[OpenAISubspace2026]` OpenAI, *Effective Subspace theorem* (`EffectiveSubspace.lean`, December 2026, explicit single-bound hyperplane form stated in Section 7);
  3. `[OpenAIZP2026]` OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, Theorem 7.6(i)–(ii) in **setting U only** (December 11, 2026; model-wise setting-R proof search is intentionally excluded—see Remark 1.1).
  The manuscript cites no internal or unreleased repository drafts; beyond the cited results in the bibliography, every step is proved in the paper.
- **[W]** Complete written proof in the paper.
- **[L] Companion Lean 4.36.0 library (`Lean/PositivitySkolemBuchi/`):** Verified **50-declaration** Lean 4.36.0 + Mathlib v4.36.0 library consisting of:
  - **41 standalone unconditional theorems** across `PowerThreshold.lean` (15 declarations), `MultibaseBuchi.lean` (11 declarations), and `PositivityAndRankFive.lean` (15 declarations) verifying core algebraic, number-theoretic, $p$-adic, and analytic inequalities and equivalences from Part I;
  - **5 unconditional headline bundles** (`theorem_A_core`–`theorem_E_core` in `Paper.lean`) packaging the machine-checked arithmetic cores of Theorems A–E with zero external hypotheses;
  - **4 typed conditional headline interfaces** (`theorem_F`–`theorem_I` in `Paper.lean`), one for each of Theorems F–I. These four interface declarations are not formalizations of Theorems F–I: each statement is a list of `Prop` fields of `CoprimeBuchiExternalModel`, `ZilberPinkRecurrenceModel`, or `ContinuousFlowModel` (`Hypotheses.lean`), and each proof returns fields of that structure that record the paper's conditional conclusions as assumptions, with zero custom axioms.
  All 50 audited declarations depend solely on standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), verified by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt`. The full analytic, Diophantine-approximation, $p$-adic, Diophantine-geometry, and complexity-theoretic proofs remain on paper (`[W]`).

## External Inputs (Section 1.2)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| OpenAI Schanuel Theorem (`[OpenAISchanuel2026]`, Theorem 1.1) | [C] | Used in Part II only: $\mathbb{Q}$-linear independence of $\{1/\log b : b \in \mathcal{B}\}$ in Section 7 (input **(CB1)**) and transcendence-degree exclusion in Lemma 10.3 (Section 10.2). |
| OpenAI Effective Subspace Theorem (`[OpenAISubspace2026]`) | [C] | Used in Part II only: explicit single-bound hyperplane form stated in Section 7 (input **(CB2)**) and invoked in Lemma 7.2. |
| OpenAI Effective Zilber–Pink Finite-Precision Comparison (`[OpenAIZP2026]`, Theorem 7.6(i)–(ii), setting U) | [C] | Used in Part II only: ordinary ultrapower setting U (no setting-R proof search), invoked in Theorems 8.1 and 8.2 (Section 8) and Lemma 10.3 (Section 10.2). |

## Headline Main Theorems and Scope Remark (Section 1)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem A (Two-Block Quantifier Alternation for Power Predicates, p. 4) | [W] | **Unconditional** (Part I); proved in Section 2 (Lemmas 2.1–2.2 and Sections 2.3–2.4), with the unrestricted r.e. upper bound of part (i) via `[KLNOW2024]` Theorem 1; arithmetic core verified in `PowerThreshold.lean` and `theorem_A_core`. |
| Theorem B (Multi-Base Büchi Undecidability, Local Grids, and Multiplication, p. 4) | [W] | **Unconditional** (Part I); proved in Section 3 (Lemmas 3.1–3.7 and Sections 3.2–3.4), with part (iv) via `[Buchi1960]` and `[Nieuwveld2026]` Theorem 2; arithmetic primitives verified in `MultibaseBuchi.lean` and `theorem_B_core`. |
| Theorem C (The $p$-Adic Unit-Root Dichotomy for Matrix Orbits, p. 5) | [W] | **Unconditional** (Part I); proved in Section 4 (Lemmas 4.1–4.4 and Section 4.3); shared $p$-adic principal-unit and square-certification primitives verified in `MultibaseBuchi.lean` and `theorem_C_core`. |
| Theorem D (Order-Six $\mathsf{coNP}$-Hardness of Positivity and Rank-Five Affine Zero Sets, p. 5) | [W] | **Unconditional** (Part I); proved in Section 5 (Lemma 5.1, Theorem 5.2, Lemma 5.3, and Theorem 5.4); six-mode expansion, Bernoulli drift, sign exactness, Markov block lifting, rank-five fourth-order obstruction, and rank-six sharpness verified in `PositivityAndRankFive.lean` and `theorem_D_core`. |
| Theorem E (Undecidability at the First Nilpotent Layer, p. 5) | [W] | **Unconditional** (Part I); proved in Section 6 (Lemma 6.1 and doubly stochastic nilpotent-block embedding); Mersenne multiplication gate and $2\times 2$ square-zero nilpotent block algebra verified in `PositivityAndRankFive.lean` and `theorem_E_core`. |
| Theorem F (Uniform Coprime Büchi Decidability and Complete Dichotomy, p. 6) | [W] | **Conditional** (Part II) on `[OpenAISchanuel2026]` Theorem 1.1 and `[OpenAISubspace2026]`; proved in Section 7 (Lemmas 7.1–7.2 and Propositions 7.3–7.4) combined with Theorem B; typed conditional interface `theorem_F` in `Paper.lean`. |
| Theorem G (Polynomial-Time Skolem and Commuting Semisimple Incidence, p. 6) | [W] | **Conditional** (Part II) on `[OpenAIZP2026]` Theorem 7.6(i)–(ii) in setting U; proved in Section 9.1 (Lemmas 9.1–9.2) via Theorems 8.1–8.2; typed conditional interface `theorem_G` in `Paper.lean`. |
| Theorem H (Sharp Complexity Threshold for Positivity: $\mathsf{P}$ at Order $\le 5$ vs. $\mathsf{coNP}$-Complete at Order $\ge 6$, p. 7) | [W] | **Conditional** (Part II) on `[OpenAIZP2026]` Theorem 7.6(i)–(ii) in setting U; proved in Sections 9.2–9.3 (Lemmas 9.3–9.5) via Theorems D, 8.1, and 8.2; typed conditional interface `theorem_H` in `Paper.lean`. |
| Theorem I (Codimension Criterion for Unbounded-Time Continuous Linear Reachability, p. 7) | [W] | Part (i) **unconditional** (Section 10.1, Lemmas 10.1–10.2); part (ii) **conditional** (Part II) on `[OpenAISchanuel2026]` Theorem 1.1 and `[OpenAIZP2026]` Theorem 7.6(ii) in setting U (Section 10.2, Lemma 10.3); typed conditional interface `theorem_I` in `Paper.lean`. |
| Remark 1.1 (Excluded setting-R results, p. 8) | [W] | Documents explicit exclusion of model-wise setting-R proof search (computable exponent $C$ for bounded-plus-unbounded continuous reachability and mixed real-and-integer exponential-algebraic reachability). |

## Part I: Unconditional Theorems (Sections 2–6)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Section 2 (Union-predicate reduction, p. 10) | [W] | Unconditional; exact $a^{\mathbb{N}}$ definability from $a^{\mathbb{N}} \cup b^{\mathbb{N}}$ verified in `PowerThreshold.lean` (`union_predicate_defines_pow_a`). |
| Lemma 2.1 (Soundness and variable counts, p. 11) | [W] | Unconditional; well-founded backward chain termination, unique $b$-floor, and greedy 4-parameter decoding verified in `PowerThreshold.lean` (`predecessor_chain_reaches_initial`, `pow_floor_unique`, `greedy_four_param_decoding`). |
| Lemma 2.2 (Baker–Wüstholz and $p$-adic separation, p. 12) | [W] | Unconditional; `[BakerWustholz1993]` plus $p$-adic non-collision at $p \mid M$, $p \nmid ab$ (integer non-collision verified in `PowerThreshold.lean`, `padic_noncollision_int`). |
| Section 2.3 (Nested-arc placement of a halting computation, pp. 13–14) | [W] | Unconditional; Erdős–Turán discrepancy, Lemma 2.2, and `[KLNOW2024]` Theorem 1 for the unrestricted r.e. upper bound, completing Theorem A(i). |
| Section 2.4 (Single increasing sequence $S = \{a^n + b^n\}$, p. 14) | [W] | Unconditional; strict monotonicity, consecutive-pair characterization $u < v < au \iff k = m+1$, and linear inversion verified in `PowerThreshold.lean` (`twoPowSeq_strictMono`, `twoPowSeq_consecutive_bounds`, `twoPowSeq_two_step_gap`, `twoPowSeq_consecutive_iff`, `twoPowSeq_linear_inversion`), completing Theorem A(ii). |
| Section 3.1 (Primitive positive calculus, p. 15) | [W] | Unconditional; `Vb` uniqueness, self-recognition, pp divisibility $b^k \mid u$, and exponent divisibility $c^l - 1 \mid c^m - 1 \iff l \mid m$ verified in `MultibaseBuchi.lean` (`Vb_unique`, `Vb_self_iff`, `buchi_divisibility_iff`, `pow_sub_one_dvd_iff`). |
| Lemma 3.1 (Single-prime valuation comparison, p. 15) | [W] | Unconditional; weak and strict $\ell$-adic valuation equivalences verified in `MultibaseBuchi.lean` (`prime_val_ge_iff_gcd_dvd`, `prime_val_gt_iff_gcd_dvd`). |
| Lemma 3.2 (Principal-unit surjectivity, p. 15) | [W] | Unconditional; binomial principal-unit step $p^{l+2} \mid (1+z)^p - (1+pz)$ verified in `MultibaseBuchi.lean` (`binomial_principal_unit_step`). |
| Section 3.2.1 (Case 1: Two shared ratios and a private prime, pp. 16–17) | [W] | Unconditional; Gelfond–Schneider density, Lemma 3.2, monomial-curve interpolation $f^P = g^Q$, and polarization (`polarization_identity` in `MultibaseBuchi.lean`). |
| Lemma 3.3 (Unordered displacement test, p. 18) | [W] | Unconditional; unified Case 2 and Case 3 offset-translation argument via irrationality of $\log_B A$. |
| Lemma 3.4 (Exact integer exponent multiplier, p. 18) | [W] | Unconditional; exact binomial multiplier inequality equivalence verified in `MultibaseBuchi.lean` (`exact_multiplier_binomial_iff`); square certification and polarization verified (`square_certification_sound`, `polarization_identity`), completing Cases 2 and 3. |
| Lemma 3.5 (Short exponent windows, p. 19) | [W] | Unconditional; Case 4 equal-support window calibration, low-order CRT correction $J$, and designated pair-sum encoding of DPRM, completing Theorem B(i). |
| Section 3.3 (The Local Grid Theorem, pp. 21–22) | [W] | Unconditional; freezing readings, empty spacing gap, rational kernel vs. linear obstruction, and $p$-adic root-factor counting, proving Theorem B(ii). |
| Lemma 3.6 (From an exponent test to unscaled multiplication, p. 23) | [W] | Unconditional; Lemma 3.2 and scale-$1$ monomial-curve interpolation. |
| Lemma 3.7 (Local $q$-adic second derivative, p. 23) | [W] | Unconditional; $q$-adic second difference producing a ratio-$2$ exponent test; together with unbiased-coin doubling (`unbiased_coin_doubling_bound` in `MultibaseBuchi.lean`), Lemma 3.6, `[Buchi1960]`, and `[Nieuwveld2026]` Theorem 2, proves Theorem B(iii)–(iv). |
| Lemma 4.1 (Limiting unit residues, p. 25) | [W] | Unconditional; Hensel projector $P$ and Vandermonde trace non-constancy. |
| Lemma 4.2 (Effective strides, p. 25) | [W] | Unconditional; Kronecker's theorem, `[Baker1975]`, and cyclotomic prime divisors. |
| Lemma 4.3 (Translated valuation reading, p. 25) | [W] | Unconditional; $p$-adic Taylor expansion and Galois-equivariant spectral projector $P_\eta$ for $r = 1$. |
| Lemma 4.4 (Nontrivial exact exponent ratio, p. 26) | [W] | Unconditional; Eisenstein, Gelfond–Schneider, and Kronecker three-index system, completing $r = 1$. |
| Section 4.3 (Two or more surviving unit roots $r \ge 2$, pp. 27–28) | [W] | Unconditional; $p$-adic matrix-exponential chart $F_s(x)$, third-derivative elimination of the center $s$, and chained forward differences, proving Theorem C. |
| Lemma 5.1 (Quadratic transient encoding, p. 28) | [W] | Unconditional; six-mode expansion, Bernoulli drift, transient window, and approximation-to-exactness/zero-freeness verified in `PositivityAndRankFive.lean` (`order_six_mode_expansion`, `bernoulli_drift_bound`, `order_six_transient_window`, `order_six_sign_exact_and_nonzero`); Markov lifting (`markov_block_pow`) proves Theorem D(i). |
| Theorem 5.2 (Locally affine zero sets at rank $\le 5$, p. 29) | [W] | Unconditional; fourth-order parabolic obstruction and rank-six sharpness verified in `PositivityAndRankFive.lean` (`rank_five_fourth_order_obstruction`, `rank_six_quadratic_encoding`). |
| Lemma 5.3 (Compactness and uniform negative balls, p. 30) | [W] | Unconditional; ODE jet compactness, Blaschke convergence, and Theorem 5.2. |
| Theorem 5.4 (Asymmetric polynomial-time lattice feasibility, p. 31) | [W] | Unconditional; CAD (`[BasuPollackRoy2006]`), Lemma 5.3, and LLL (`[LLL1982]`) slice recursion, completing Theorem D(ii). |
| Lemma 6.1 (Mersenne multiplication gate, p. 32) | [W] | Unconditional; complete soundness and completeness equivalence, plus Mersenne divisibility, geometric-sum congruence, and $2\times 2$ square-zero nilpotent block commutativity and powers verified in `PositivityAndRankFive.lean` (`mersenne_dvd_iff`, `geom_sum_two_pow`, `geom_sum_two_pow_mod_and_ge`, `nilpotent_layer_multiplication_gate`, `nilpotentBlock_mul`, `nilpotentBlock_comm`, `nilpotentBlock_pow`), proving Theorem E. |

## Part II: Conditional Theorems (Sections 7–10)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma 7.1 (Bounded lattice sections via dual flags, p. 34) | [W] | Unconditional linear-algebra and local-to-global lattice reduction inside Section 7.1. |
| Lemma 7.2 (Effective separation of short sums, p. 35) | [W] | Conditional on **(CB2)** (`[OpenAISubspace2026]`). |
| Proposition 7.3 (No free initial segment, p. 35) | [W] | Conditional on **(CB2)** via Lemma 7.2. |
| Proposition 7.4 (Simultaneous interior lifting, p. 36) | [W] | Conditional on **(CB1)** (`[OpenAISchanuel2026]` Theorem 1.1); unit lower-triangular flags, Weyl equidistribution, and Kronecker homothety removal; combined with Lemma 3.2 and Proposition 7.3, proves Theorem F. |
| Theorem 8.1 (Polylogarithmic division-point separation, p. 38) | [W] | Conditional on `[OpenAIZP2026]` Theorem 7.6(ii) in setting U; path-pair PG triple on level-four cover. |
| Theorem 8.2 (Polynomial small witnesses for Mordell–Lang, p. 39) | [W] | Conditional on `[OpenAIZP2026]` Theorem 7.6(i)–(ii) in setting U; monodromy coset locus, subgroup degree/lattice bounds, rational Hodge-vector system, and radial monomial quotient. |
| Lemma 9.1 (Frozen-equation bound, p. 40) | [W] | Conditional on setting-U Theorem 8.2(i); proves Theorem G(i). |
| Lemma 9.2 (Polynomial relation lattice, p. 41) | [W] | Conditional on setting-U Theorem 8.2 (or classical Masser); combined with Theorem 8.2(i),(iii) and `[Lenstra1983]`, proves Theorem G(ii). |
| Lemma 9.3 (Radial-shell separation, p. 41) | [W] | Conditional on setting-U Theorem 8.1 and Lemma 9.1; proves Theorem H(i). |
| Lemma 9.4 (Uniform torus return bound, p. 42) | [W] | Conditional on setting-U Theorem 8.1; Fejér-kernel convolution and character-sum cancellation. |
| Lemma 9.5 (Exponential cutoff for the first negative term, p. 42) | [W] | Conditional on setting-U Lemmas 9.1–9.4 and `[Renegar1992]`; combined with Theorems D(i) and H(i), proves Theorem H(iii); combined with Theorem 5.4 and Lemma 5.3, proves Theorem H(ii) (Section 9.3, p. 43; dominant-root eventual positivity algebraic core verified in `PositivityAndRankFive.lean`, `dominant_root_eventual_pos`). |
| Lemma 10.1 (Effective limiting target and exponential approach, p. 44) | [W] | **Unconditional**; real quantifier elimination and lexicographic rate ordering. |
| Lemma 10.2 (Recurrent hits in codimension at most one, p. 45) | [W] | **Unconditional**; $\mathbb{R}_{\mathrm{an},\exp}$ cylindrical cell decomposition and intermediate value theorem; together with Lemma 10.1, proves Theorem I(i). |
| Lemma 10.3 (Arithmetic exclusion in codimension two, p. 45) | [W] | **Conditional** on `[OpenAISchanuel2026]` Theorem 1.1 and `[OpenAIZP2026]` Theorem 7.6(ii) in setting U (no setting R); fourth-power Kummer comparison graph with free coordinate $t$, proving Theorem I(ii). |

## Paper-to-Lean Map (All 50 Audited Declarations)

Every declaration below is audited by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt` using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| # | Lean declaration (`PositivitySkolemBuchi.*`) | Module | Paper reference | Scope / Fidelity |
| --- | --- | --- | --- | --- |
| 1 | `multDependent_refl` | `PowerThreshold.lean` | Section 2 (p. 10) | Unconditional reflexivity of multiplicative dependence. |
| 2 | `multDependent_symm` | `PowerThreshold.lean` | Section 2 (p. 10) | Unconditional symmetry of multiplicative dependence. |
| 3 | `multDependent_trans` | `PowerThreshold.lean` | Section 2 (p. 10) | Unconditional transitivity of multiplicative dependence. |
| 4 | `multDependent_prime_dvd_iff` | `PowerThreshold.lean` | Section 2 & Section 3.2 (pp. 10, 16) | Unconditional equal-prime-support criterion for dependent bases. |
| 5 | `multIndependent_of_coprime` | `PowerThreshold.lean` | Section 2 & Theorem B(iv) (pp. 4, 10) | Unconditional multiplicative independence of coprime bases $> 1$. |
| 6 | `union_predicate_defines_pow_a` | `PowerThreshold.lean` | Section 2 (p. 10), Theorem A(i) | Unconditional exact equivalence $P(x) \land P(ax) \iff x \in a^{\mathbb{N}}$. |
| 7 | `pow_floor_unique` | `PowerThreshold.lean` | Section 2.1, eq. (1) (p. 11) | Unconditional uniqueness of the $b$-floor bracket $b^i \le Y < b \cdot b^i$. |
| 8 | `greedy_four_param_decoding` | `PowerThreshold.lean` | Lemma 2.1 (p. 11) | Unconditional exact greedy 4-parameter decoding $x = F + P + A + K$. |
| 9 | `twoPowSeq_strictMono` | `PowerThreshold.lean` | Section 2.4 (p. 14) | Unconditional strict monotonicity of $U_n = a^n + b^n$. |
| 10 | `twoPowSeq_consecutive_bounds` | `PowerThreshold.lean` | Section 2.4 (p. 14) | Unconditional consecutive-term inequalities $U_n < U_{n+1} < a U_n$. |
| 11 | `twoPowSeq_two_step_gap` | `PowerThreshold.lean` | Section 2.4 (p. 14) | Unconditional two-step separation $a U_n < U_{n+2}$. |
| 12 | `twoPowSeq_consecutive_iff` | `PowerThreshold.lean` | Section 2.4, eq. (11) (p. 14) | Unconditional exact consecutive-pair recognition $U_m < U_k < a U_m \iff k = m+1$. |
| 13 | `twoPowSeq_linear_inversion` | `PowerThreshold.lean` | Section 2.4 (p. 14) | Unconditional exact linear recovery of $a^n$ and $b^n$ from $(U_n, U_{n+1})$. |
| 14 | `padic_noncollision_int` | `PowerThreshold.lean` | Lemma 2.2 (p. 12) | Unconditional $p$-adic non-collision $M(b^u - a^k) \ne b^{u-q}$ for $p \mid M, p \nmid b$. |
| 15 | `predecessor_chain_reaches_initial` | `PowerThreshold.lean` | Lemma 2.1 (p. 11) | Unconditional well-founded backtracking termination to the initial anchor. |
| 16 | `Vb_unique` | `MultibaseBuchi.lean` | Section 3.1 (p. 15) | Unconditional uniqueness of the Büchi valuation $V_b(x, y)$. |
| 17 | `Vb_self_iff` | `MultibaseBuchi.lean` | Section 3.1 (p. 15) | Unconditional exact recognition $V_b(X, X) \iff \exists k,\, X = b^k$. |
| 18 | `buchi_divisibility_iff` | `MultibaseBuchi.lean` | Section 3.1 (p. 15) | Unconditional exact primitive positive divisibility $b^k \mid u \iff \exists Z,\, V_b(u + b^k, Z) \land b^k \le Z$. |
| 19 | `prime_val_ge_iff_gcd_dvd` | `MultibaseBuchi.lean` | Lemma 3.1 (p. 15) | Unconditional exact weak valuation comparison $\nu_\ell(X) \ge \nu_\ell(Y) \iff \gcd(\ell X, Y) \mid X$. |
| 20 | `prime_val_gt_iff_gcd_dvd` | `MultibaseBuchi.lean` | Lemma 3.1 (p. 15) | Unconditional exact strict valuation comparison $\nu_\ell(X) > \nu_\ell(Y) \iff \gcd(\ell X, \ell Y) \mid X$. |
| 21 | `pow_sub_one_dvd_iff` | `MultibaseBuchi.lean` | Section 3.1 (p. 15) | Unconditional exact exponent divisibility $c^l - 1 \mid c^m - 1 \iff l \mid m$. |
| 22 | `exact_multiplier_binomial_iff` | `MultibaseBuchi.lean` | Lemma 3.4, eq. (15) (p. 18) | Unconditional exact binomial multiplier inequality equivalence $y = dx$. |
| 23 | `unbiased_coin_doubling_bound` | `MultibaseBuchi.lean` | Section 3.4(c) (p. 24) | Unconditional weighted-average doubling bound via $1 - \alpha^2 - \beta^2 = 2\alpha\beta$. |
| 24 | `square_certification_sound` | `MultibaseBuchi.lean` | Section 3.2.2 (p. 19) | Unconditional soundness of linear square certification $a_0 = 1 + Dx, b_0 = (1 + Dx)^2$. |
| 25 | `polarization_identity` | `MultibaseBuchi.lean` | Section 3.2.1, eq. (13) & Section 3.4 (pp. 17, 23) | Unconditional exact Diophantine polarization identity $2 D^2 xy$. |
| 26 | `binomial_principal_unit_step` | `MultibaseBuchi.lean` | Lemma 3.2 (p. 15) | Unconditional principal-unit lifting step $p^{l+2} \mid (1 + z)^p - (1 + pz)$. |
| 27 | `rank_five_fourth_order_obstruction` | `PositivityAndRankFive.lean` | Theorem 5.2 (p. 29) | Unconditional exact fourth-order parabolic obstruction forcing $c = 0$. |
| 28 | `rank_six_quadratic_encoding` | `PositivityAndRankFive.lean` | Section 5.2 (p. 30) | Unconditional exact rank-six Manders–Adleman sign equivalence and zero-freeness. |
| 29 | `order_six_mode_expansion` | `PositivityAndRankFive.lean` | Section 5.1 (p. 29) | Unconditional exact 6-mode trigonometric/exponential expansion of $v_n$. |
| 30 | `bernoulli_drift_bound` | `PositivityAndRankFive.lean` | Lemma 5.1 (p. 28) | Unconditional Bernoulli lower bound $n\delta \le (1 + \delta)^n - 1$. |
| 31 | `order_six_transient_window` | `PositivityAndRankFive.lean` | Lemma 5.1 (p. 28) | Unconditional transient-window cutoff $n \le 2MP$. |
| 32 | `order_six_sign_exact_and_nonzero` | `PositivityAndRankFive.lean` | Lemma 5.1, eq. (26) (p. 28) | Unconditional exactness $D^2 - \tfrac14 < 0 \iff I = 0$ and gap $|D^2 - \tfrac14| \ge \tfrac{3}{16}$. |
| 33 | `markov_block_pow` | `PositivityAndRankFive.lean` | Section 5.1 (p. 29) | Unconditional idempotent-orthogonal power identity $(J + T)^n = J + T^n$ ($n \ge 1$). |
| 34 | `dominant_root_eventual_pos` | `PositivityAndRankFive.lean` | Section 9.2 (p. 42) | Unconditional dominant-root eventual positivity inequality. |
| 35 | `mersenne_dvd_iff` | `PositivityAndRankFive.lean` | Lemma 6.1 (p. 32) | Unconditional exact Mersenne divisibility $2^t - 1 \mid 2^w - 1 \iff t \mid w$. |
| 36 | `geom_sum_two_pow` | `PositivityAndRankFive.lean` | Lemma 6.1 (p. 32) | Unconditional geometric-sum identity $(2^t - 1)\sum_{j < k} 2^{tj} = 2^{tk} - 1$. |
| 37 | `geom_sum_two_pow_mod_and_ge` | `PositivityAndRankFive.lean` | Lemma 6.1 (p. 32) | Unconditional congruence $\sum_{j < k} 2^{tj} \equiv k \pmod{2^t - 1}$ and lower bound $\ge k$. |
| 38 | `nilpotent_layer_multiplication_gate` | `PositivityAndRankFive.lean` | Lemma 6.1, eq. (28) (p. 32) | Unconditional complete soundness and completeness equivalence of the multiplication gate. |
| 39 | `nilpotentBlock_mul` | `PositivityAndRankFive.lean` | Section 6 (p. 32) | Unconditional multiplication law for $2\times 2$ square-zero nilpotent blocks. |
| 40 | `nilpotentBlock_comm` | `PositivityAndRankFive.lean` | Section 6 (p. 32) | Unconditional commutativity of $2\times 2$ square-zero nilpotent blocks. |
| 41 | `nilpotentBlock_pow` | `PositivityAndRankFive.lean` | Section 6 (p. 32) | Unconditional exact $n$-th power law for $2\times 2$ square-zero nilpotent blocks. |
| 42 | `theorem_A_core` | `Paper.lean` | Theorem A (p. 4) | **Unconditional** bundle wiring #6, #8, #12, and #14 (zero external hypotheses). |
| 43 | `theorem_B_core` | `Paper.lean` | Theorem B (p. 4) | **Unconditional** bundle wiring #18, #19, #21, #22, #25, and #26 (zero external hypotheses). |
| 44 | `theorem_C_core` | `Paper.lean` | Theorem C (p. 5) | **Unconditional** bundle wiring #17, #24, and #26 (zero external hypotheses). |
| 45 | `theorem_D_core` | `Paper.lean` | Theorem D (p. 5) | **Unconditional** bundle wiring #27, #28, #29, and #32 (zero external hypotheses). |
| 46 | `theorem_E_core` | `Paper.lean` | Theorem E (p. 5) | **Unconditional** bundle wiring #38, #40, and #41 (zero external hypotheses). |
| 47 | `theorem_F` | `Paper.lean` | Theorem F (p. 6) | Typed conditional headline interface over `CoprimeBuchiExternalModel` (records external hypotheses and conclusions; not a formalization). |
| 48 | `theorem_G` | `Paper.lean` | Theorem G (p. 6) | Typed conditional headline interface over `ZilberPinkRecurrenceModel` (setting U only; not a formalization). |
| 49 | `theorem_H` | `Paper.lean` | Theorem H (p. 7) | Typed conditional headline interface over `ZilberPinkRecurrenceModel` (setting U only; not a formalization). |
| 50 | `theorem_I` | `Paper.lean` | Theorem I (p. 7) | Typed conditional headline interface over `ContinuousFlowModel` (setting U only; not a formalization). |

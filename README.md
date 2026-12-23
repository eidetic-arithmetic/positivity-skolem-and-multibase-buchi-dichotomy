# Positivity, Skolem, Two-Power Quantifier Alternation, and the Multi-Base Büchi Dichotomy

A 48-page monograph and companion Lean 4.36.0 + Mathlib v4.36.0 library establishing nine sharp decidability, definability, and complexity theorems for exponential predicates, linear recurrence sequences, and matrix reachability—cleanly partitioned into five **unconditional classical theorems** (**Part I**, Theorems A–E) and four **conditional theorems** resting on explicitly isolated December 2026 Diophantine-geometry preprints (**Part II**, Theorems F–I).

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 48 pp.)](papers/positivity-skolem-and-multibase-buchi-dichotomy/Positivity-Skolem-and-Multibase-Buchi-Dichotomy.pdf) · [LaTeX source](papers/positivity-skolem-and-multibase-buchi-dichotomy/Positivity-Skolem-and-Multibase-Buchi-Dichotomy.tex) · [Proof audit](papers/positivity-skolem-and-multibase-buchi-dichotomy/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/PositivitySkolemBuchi.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt)

## Attribution clarification — 23 December 2026

The historical claim in the original abstract and discussion of Theorem A(i) that the paper settles the two-block question of Karimov, Luca, Nieuwveld, Ouaknine and Worrell (KLNOW) needs correction. **Sean Reid had already established the two-block reduction** for multiplicatively independent bases, with two existential powers of one base followed by five universal powers of that base and two of the other. This gives recursively enumerable completeness, hence the dual co-recursively enumerable completeness. The public proof of both directions appeared in [PR 8 on 11 December 2026](https://github.com/sean-reid/PresburgerPowers/pull/8); its [Theorem A declaration](https://github.com/sean-reid/PresburgerPowers/blob/107837900d1fdb8dbd6b4561b64bcf8700cee74c/PresburgerPowers/Main.lean#L8-L12), [computability/completeness development](https://github.com/sean-reid/PresburgerPowers/pull/12), and [tagged release v0.2.0 of 12 December](https://github.com/sean-reid/PresburgerPowers/releases/tag/v0.2.0) precede the 13 December local draft. The written result is S. Reid, [*The ∃∀ fragment of Presburger arithmetic with two power predicates is undecidable*, arXiv:2612.19489v1](https://arxiv.org/abs/2612.19489v1), submitted 11 December. The [tagged completeness declaration](https://github.com/sean-reid/PresburgerPowers/blob/91b7292e03e34624ba20631ebbf20164f769dda9/PresburgerPowers/Corollary.lean#L6-L23) explicitly takes the logarithmic bound, machine universality and existential-decision inputs.

The local paper instead supplies a different coding/placement argument with four parameters, an explicitly bounded single-integer outer witness with thirteen inner variables, a definitional union-predicate observation, and the bounded sum-of-powers variant. The bare unbounded $\exists^4\forall^9$ conclusion follows already from Reid's smaller prefix by padding; it is not a sharper prefix claim. For the sum case, the relevant additional distinction is bounded quantifier control, not first qualitative undecidability (see [Karimov–Nieuwveld–Ouaknine, September 2026](https://arxiv.org/pdf/2609.20415v1)). The separate [One Power Witness paper](https://github.com/eidetic-arithmetic/one-power-witness) credits and uses Reid's reduction with additional witness compression. The historical records establish earlier public disclosure, not dependence or independence of proofs.

This documentation clarification leaves the released PDF, TeX, release tags and Lean files unchanged; the printed attribution is to be corrected in a later manuscript edition. It does not change Theorem A's mathematical statements or the existing limits of Lean verification.

## The results

### Part I: Unconditional classical theorems (Sections 2–6)

- **Theorem A (Two-block quantifier alternation for power predicates; Section 2).** For every multiplicatively independent pair $a, b > 1$, the $\exists^*\forall^*$ theory of $(\mathbb{N}, 0, 1, +, <, a^{\mathbb{N}}, b^{\mathbb{N}})$ (and of $a^{\mathbb{N}} \cup b^{\mathbb{N}}$, and over $\mathbb{Z}$) is recursively enumerable complete already at $\exists^4\forall^9$ and $\exists x\,\forall y_1, \dots, y_{13} \le x$ (the alternative construction and bounded forms are distinct from Reid's earlier resolution; see the dated attribution note above). The same bounded hardness holds for the single strictly increasing sequence $S = \{a^n + b^n : n \in \mathbb{N}\}$ at $\exists^4\forall^{18}$ and $\exists^1\forall^{26}$.
- **Theorem B (Multi-base Büchi undecidability, local grids, and multiplication; Section 3).** For every finite base set $\mathcal{B} \subset \mathbb{Z}_{\ge 2}$: (i) primitive positive truth in $(\mathbb{N}, 0, 1, +, (V_b)_{b \in \mathcal{B}})$ is recursively enumerable complete with boundedly many variables whenever two multiplicatively independent bases share a prime (covering all four exhaustive prime-support geometries); (ii) whenever $\gcd(\mathcal{B}) > 1$, a quantitative Local Grid Theorem shows that every existentially definable set contains a full-dimensional arithmetic grid around almost every point of any affinely spanning polynomial image, ruling out existential multiplication and yielding an $\Omega(\log\log X)$ formula-length lower bound for squaring and multiplication on $[X, 2X]$; (iii) whenever $\gcd(\mathcal{B}) = 1$ and an independent pair shares a prime, ordinary multiplication is primitive positively definable; and (iv) for at most two pairwise coprime multiplicative-dependence clusters, existential decidability holds unconditionally via Büchi and Nieuwveld.
- **Theorem C (The $p$-adic unit-root dichotomy for matrix orbits; Section 4).** For a prime $p$ and an integral matrix $M$ with irreducible nondegenerate characteristic polynomial $\chi_M$ of degree $d \ge 2$, ordinary multiplication is existentially definable (equivalently, every r.e. relation is primitive positively definable) in $(\mathbb{N}, 0, 1, +, V_p, \{M^n : n \ge n_*\})$ if and only if at least one root of $\chi_M$ is a $p$-adic unit ($\chi_M(X) \not\equiv X^d \pmod p$).
- **Theorem D (Order-six $\mathsf{coNP}$-hardness of Positivity and rank-five affine zero sets; Section 5).** (i) Positivity and Strict Positivity are $\mathsf{coNP}$-hard on simple nondegenerate integer recurrences of every fixed order $d \ge 6$ (with roots in $\mathbb{Q}(i)$, a unique positive dominant root, and no zero terms) and for stationary return probabilities $(P^n)_{11} \ge 1/s$ of rapidly mixing $s \times s$ doubly stochastic chains for every fixed $s \ge 7$. (ii) Every nonnegative real analytic function of translation rank at most $5$ has locally affine zero locus, yielding a deterministic polynomial-time algorithm for degree-$\le 4$ box feasibility at rank $\le 5$ versus $\mathsf{NP}$-completeness at rank $6$.
- **Theorem E (Undecidability at the first nilpotent layer; Section 6).** Exact hyperplane reachability $\mathbf{1}_F^\top P_1^{n_1}\cdots P_s^{n_s} p(z) = \tfrac{1}{2}$ for fixed commuting invertible rational doubly stochastic matrices with a single square-zero nilpotent layer ($2\times 2$ blocks $\lambda_i(I + a_i E_{12})$) is recursively enumerable complete.

### Part II: Conditional theorems on effective Diophantine geometry (Sections 7–10)

- **Theorem F (Uniform coprime Büchi decidability and complete dichotomy; Section 7).** Conditional on OpenAI's Schanuel theorem and effective Subspace theorem, existential arithmetic with ordered addition and any finite set of pairwise coprime Büchi predicates (and additional pure power predicates coprime to the valuation bases) is uniformly decidable, completing the full existential and multiplication-definability dichotomy for every finite collection of bases $\mathcal{B} \subset \mathbb{Z}_{\ge 2}$.
- **Theorem G (Polynomial-time Skolem and commuting semisimple incidence; Sections 8 and 9.1).** Conditional on OpenAI's effective Zilber–Pink finite-precision comparison theorem (Theorem 7.6(i)–(ii) in setting U), the complete zero set of a fixed-order rational linear recurrence and Boolean polynomial incidence for commuting semisimple rational matrices in fixed dimension and generator count are both decidable in deterministic polynomial time.
- **Theorem H (Sharp complexity threshold for Positivity; Sections 8, 9.2, and 9.3).** Conditional on OpenAI's effective Zilber–Pink theorem (Theorem 7.6(i)–(ii) in setting U), binary sign evaluation lies in $\mathsf{P}$ for arbitrary root multiplicities, Positivity and Strict Positivity lie in $\mathsf{P}$ through order $5$ (arbitrary multiplicities), at arbitrary fixed order with at most one simple nonreal conjugate pair, and for $\le 6$-state Markov chains, and jump to $\mathsf{coNP}$-complete at every fixed order $d \ge 6$ (and $\ge 7$-state Markov chains).
- **Theorem I (Codimension criterion for unbounded-time continuous linear reachability; Section 10).** Part (i) proves unconditionally that the limiting target $L \subset \mathbb{T}^d$ of a diagonalizable real algebraic flow $e^{tA}$ is effectively semialgebraic, with exponential approach $\operatorname{dist}(Y_t, L) < e^{-at}$ and recurrent bounded-gap hits whenever $\dim L \ge d - 1$. Part (ii), conditional on OpenAI's Schanuel theorem and effective Zilber–Pink theorem (Theorem 7.6(ii) in setting U, no setting-R input), proves $\operatorname{dist}(z(t), Z) > \exp(-(2 + \log t)^C)$ when $\dim Z \le d - 2$, making unbounded-time semialgebraic reachability decidable via $\dim L \ge d - 1$.

## External hypotheses and formalization status

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/PositivitySkolemBuchi/`) verifies **50 audited declarations** using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`; see [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt)):
- **41 standalone unconditional theorems** across `PowerThreshold.lean` (15 declarations: multiplicative dependence/independence, union-predicate separation, unique $b$-floor, greedy 4-parameter decoding, consecutive-pair recognition and linear inversion for $a^n + b^n$, $p$-adic non-collision, and well-founded backtracking termination), `MultibaseBuchi.lean` (11 declarations: `Vb` uniqueness, self-recognition, primitive positive divisibility, weak and strict single-prime valuation comparisons, exponent-divisibility congruence, exact-multiplier binomial inequalities, unbiased-coin doubling, square certification, polarization, and the principal-unit binomial step), and `PositivityAndRankFive.lean` (15 declarations: rank-five fourth-order parabolic obstruction, rank-six quadratic encoding, order-six 6-mode expansion, Bernoulli drift, transient-window cutoff, sign exactness and zero-freeness, Markov block power lifting, dominant-root eventual positivity, Mersenne divisibility, geometric-sum congruence, complete soundness and completeness of the nilpotent-layer multiplication gate, and $2\times 2$ square-zero nilpotent block commutativity and powers).
- **5 unconditional headline core bundles** (`theorem_A_core`–`theorem_E_core` in `Paper.lean`), packaging the machine-checked arithmetic cores of Theorems A–E with zero external hypotheses.
- **4 typed conditional headline interfaces** (`theorem_F`–`theorem_I` in `Paper.lean`), one for each of Theorems F–I. These are not formalizations of the headline conditional theorems: each statement is a list of `Prop` fields of `CoprimeBuchiExternalModel`, `ZilberPinkRecurrenceModel`, or `ContinuousFlowModel` (`Hypotheses.lean`), and each proof returns fields of that structure that record the paper's conditional results as assumptions; there are no custom axioms.

The full analytic, Diophantine-approximation, $p$-adic, Diophantine-geometry, and complexity-theoretic proofs remain on paper (`[W]`). See [PROOF-AUDIT.md](papers/positivity-skolem-and-multibase-buchi-dichotomy/PROOF-AUDIT.md) for the claim-by-claim status and complete 50-declaration Paper-to-Lean map across all 48 pages.

The three non-classical external inputs (used solely in Part II, Theorems F–I) are:
- OpenAI, *Schanuel's conjecture*, Theorem 1.1 (December 11, 2026; used in Theorems F and I).
- OpenAI, *Effective Subspace theorem* (`EffectiveSubspace.lean`, December 2026; used in Theorem F).
- OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, Theorem 7.6(i)–(ii) in setting U (December 11, 2026; used in Theorems G, H, and I; model-wise setting-R proof search is intentionally excluded—see Remark 1.1).

## Build and verify

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

Inside the monorepo with the shared Mathlib cache:

```sh
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

Rebuild the 48-page PDF (three passes):

```sh
cd papers/positivity-skolem-and-multibase-buchi-dichotomy
pdflatex -interaction=nonstopmode -halt-on-error Positivity-Skolem-and-Multibase-Buchi-Dichotomy.tex
pdflatex -interaction=nonstopmode -halt-on-error Positivity-Skolem-and-Multibase-Buchi-Dichotomy.tex
pdflatex -interaction=nonstopmode -halt-on-error Positivity-Skolem-and-Multibase-Buchi-Dichotomy.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.

## Research drafts

- [Hidden clocks: decision classification for simple recurrence ranges](research-drafts/recurrence-ranges/README.md) (December 23, 2026 draft edition). Existing release and Lean audit remain unchanged.

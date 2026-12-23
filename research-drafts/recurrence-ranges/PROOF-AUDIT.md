# Proof map, external inputs and prior work

| Claim | Location | Verification boundary |
| --- | --- | --- |
| Factor-by-factor criterion, signed extension, one bounded-witness hard prefix | [Hidden Clocks, §1](exponential-orbits/hidden-clocks.tex#L45-L106) | Written proof with assumptions in the same section |
| Effective preparation and finite exceptions | [§1, Inputs and Effectiveness](exponential-orbits/hidden-clocks.tex#L108-L145) | Requires Semisimple 1.1 and Insertions (7), with effective algebraic relations and positivity tests |
| Positive side: one field and Presburger reductions | [§2](exponential-orbits/hidden-clocks.tex#L146-L195) | Written common-field/trace argument, cut elimination in Powers §6 |
| Exact trajectory charts and Galois-orbit readings | [§3, Theorem 3.1](exponential-orbits/hidden-clocks.tex#L196-L232) | Uses finite-list Lemma 3.2 and congruence separation Lemma 3.3 |
| Finite list of coefficient orbits from mixed-source samples | [§3](exponential-orbits/hidden-clocks.tex#L241-L354) | Finite-rank unit equations and effective coset coverage via Semisimple |
| Separate unwanted charts by good reduction | [§3](exponential-orbits/hidden-clocks.tex#L357-L474) | Scalar support theorem plus tuple character argument and positive patches |
| Quantifier packing, universal test and placement hypotheses | [§§4–5](exponential-orbits/hidden-clocks.tex#L476-L722) | Distinguish exact hypotheses on clock readings, small-value measure and translated separation from the claims that meet them |
| First hard case, incommensurate real scales | [§6](exponential-orbits/hidden-clocks.tex#L725-L792) | Explicit orientation and size cap |
| Second hard case, nonreal dominant root of an active factor | [§7](exponential-orbits/hidden-clocks.tex#L793-L941) | Quantitative phase and interference estimates |
| Recursive enumerability of unrestricted two-block theory and existential decidability | [Final proof](exponential-orbits/hidden-clocks.tex#L942-L949) | Images, Theorem 1.1: decide existence of a violating tuple |

This is a public research draft of the complete written manuscript and the principal dependencies. No end-to-end formal verification, independent proof audit, or numerical implementation of the general algorithm was performed for this edition. The predecessor's 50 audited Lean declarations are not a proof of these statements.

## The cited arithmetic inputs

- [Images §1](exponential-orbits/sparse-images.tex) states the effective equality and ordered-existential inputs, citing Alpöge and Claude's effective Subspace theorem ([source statement archive](https://alpo.ge/statements_only.tar.gz)) and an alternative through Mixed. The general result uses Semisimple.
- [Semisimple §1](exponential-orbits/semisimple.tex) gives its coefficient field and reachability/decision assumptions. Its Chamber Lemma in §3 supplies a quantitative lower bound for nonzero polynomial outputs that cannot vary through an interval.
- [Synchronization](exponential-orbits/synchronization.tex), inequalities (8)–(10), and [Insertions](exponential-orbits/insertions.tex), separation estimate (7), carry this estimate through bounded-format phase tests, finite conjunctions and dense rotation return bounds. Lower bounds are of the form exp(-C(1+log(2+|u|))^C).
- Explicit source citations: [OpenAI, Schanuel Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L155-L166); [Effective mixed Zilber–Pink Theorem 7.6](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2831-L2862) and [Lemma 7.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2310-L2329), with the stated finite-precision and settings U/R hypotheses. Unlike the parent public Theorem G, the general recurrence classifier expressly uses setting R through its companions. These inputs do not themselves assert the recurrence-range classification.
- For the chart argument, [Evertse, Schlickewei and Schmidt, finite-rank unit equation theorem](https://arxiv.org/pdf/math/0409604v1), [Laurent's theorem on tori](https://doi.org/10.1007/BF01388597), and [Corrales-Rodrigáñez and Schoof, support theorem](https://doi.org/10.1006/jnth.1997.2114) are antecedents. A qualitative finite coset description must not be confused with effective coverage, which uses Semisimple.

## Earlier results and limits of originality

- [Semënov, 1980](https://doi.org/10.1070/IM1980v015n02ABEH001252) and [Tong, Theorems 2.27 and 3.5](https://arxiv.org/pdf/2401.07998v3): ordered additive structure with sparse regular sequences. The positive irreducible case has classical precedents; fixed congruence periodicity here uses the invariant integral lattice.
- [Hieronymi–Schulz](https://arxiv.org/pdf/2110.11858v2) and [Reid](https://arxiv.org/pdf/2612.19489v3) handle independent power predicates and respective logical reductions.
- **Karimov, Nieuwveld and Ouaknine, September 2026, [Theorems 7–9 and §§1.4–1.5](https://arxiv.org/pdf/2609.20415v1)** already prove first-order undecidability for exactly two dominant roots of non-torsion ratio (even with repeated lower roots), discuss independent real roots, and give an example where a larger root hides a quadratic oscillation. The December manuscript must not be presented as the first qualitative undecidability result in these cases. Its intended advances are the effective criterion for all active factors and mixtures of simple sources, exact source recovery without indexing, and explicit bounded prefix. The new theorem's simplicity hypothesis is stricter and its scope differs from the September result.
- [Nieuwveld–Ouaknine](https://arxiv.org/pdf/2507.16581v1) and [Goel](https://github.com/david44hello/paper_monadic-theory-linear-recurrence-values/blob/b4e1b2a3234436892195989259b55b3a851a43e0/paper/Goel_monadic_theory_linear_recurrence_values_v1.06.tex#L120-L134) concern monadic theory over order, without addition. Their decision results do not contradict first-order undecidability here.
- The [earlier public Theorem A](../../papers/positivity-skolem-and-multibase-buchi-dichotomy/Positivity-Skolem-and-Multibase-Buchi-Dichotomy.tex#L104-L116) covers the sum-range case. It is not the general classification.

## Finite checks and dates

The example of the two conjugate roots of X²−5X+5 has trace sequence 2, 5, 15, 50, 175, 625, 2250, 8125, ... . Both roots exceed one; they are multiplicatively independent (use conjugation), but only one is maximal in this irreducible factor. Adding 2^n introduces an independent active factor. The logical criterion is not a statement about the multiplicative rank of every root.

A JavaScript exact-integer fixture checked the trace recurrence and recovered the two powers 2^n and 3^n from consecutive sum-range samples for n=0,...,18, via 3u_n−u_(n+1) and u_(n+1)−2u_n. It tests illustrative identities, not source recovery for arbitrary unions, the algorithm, or the hardness theorem.

Original manuscript dated December 13, 2026; latest source bytes pinned from Math snapshot `875255dc2e08c39fcf55c6a598bc08be4efe71f1` for this public edition. Original proofs and bylines unchanged; this draft edition first appears here December 23. Source provenance and SHA-256 checks are recorded separately. No claim to first discovery or an independent formal certificate is made.

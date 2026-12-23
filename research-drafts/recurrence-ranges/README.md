# Hidden clocks in the values of linear recurrences

**Research draft (original manuscript December 13, 2026; public draft collection December 23, 2026).** Research draft for the Jason Gray mathematics programme. Original authorship/date and source are retained. A sequel to Theorem A of the public Positivity, Skolem, Two-Power Quantifier Alternation, and Multi-Base Büchi Dichotomy monograph, not a replacement.

[Lead paper PDF](exponential-orbits/hidden-clocks.pdf) · [LaTeX source](exponential-orbits/hidden-clocks.tex) · [Proof/dependency and literature guide](PROOF-AUDIT.md) · [Exact source provenance](SOURCE-BLOBS.tsv)

## What the theorem says

For ordered addition on the natural numbers, let finitely many unary predicates be finite unions of nonnegative ranges of simple integer linear recurrences with rational recurrence data. No source identities or indices are named. Split progressions to remove torsion root ratios, make real roots positive, combine equal terms and discard sources with only finitely many nonnegative readings. A factor of the remaining minimal recurrence polynomial is active if its **own** maximal root modulus exceeds one.

Theorem 1.1 gives decision for the full first-order theory exactly when:
1. Each active irreducible factor has a unique root of maximal modulus and that root is real.
2. The collection of positive maximal moduli of the active factors has multiplicative rank at most one.

Otherwise the existential-then-universal theory is recursively enumerable complete already for a single integer witness x ≥ 0 and a fixed number of universal arguments between 0 and x. The entire existential fragment stays decidable. There is a signed version over the integers, discarding only finite ranges.

This classification uses the specified arithmetic inputs (below) for effectivity and the full result. It does not cover repeated roots or give a minimum universal block size. The criterion is assessed factor by factor, not by all individual roots globally. One irreducible trace with a strictly dominant positive root may be decidable even though smaller conjugates are multiplicatively independent of it. Another constituent may be hard even when hidden under a much larger leading term.

The construction of finite charts recovering an entire trajectory from an unlabelled union is a separate result, Theorem 3.1, and deserves independent attention. Samples may come from several sources in the union.

## Reading sequence

- [Hidden clocks](exponential-orbits/hidden-clocks.pdf): main theorem and proof, including source recovery, placement and both negative cases.
- [Addition with images of exponential maps](exponential-orbits/sparse-images.pdf), [Semialgebraic reachability for commuting semisimple dynamics](exponential-orbits/semisimple.pdf), and [Mandatory readings and free insertions](exponential-orbits/insertions.pdf): decision and quantitative separation inputs. The supporting [Mixed](exponential-orbits/mixed.pdf), [Synchronization](exponential-orbits/synchronization.pdf), [Sorting](exponential-orbits/sorted.pdf), [Shells](exponential-orbits/shells.pdf), and [exponential-support proofs](exponential-support/) are supplied in their original layout.
- [Power thresholds](exponential-orbits/power-threshold.pdf) and [Residuals](exponential-orbits/residuals.pdf): lower-order results, smaller quantifier reductions, and ordered-cut elimination. Their references to [Alternation](exponential-orbits/alternation.pdf), [Clusters](exponential-orbits/clusters.pdf) and [Copies](exponential-orbits/copies.pdf) are also included. The low-order results have distinct hypotheses and proof inputs.
- The bounded existential-decision companion uses the effective Subspace Theorem input; see [sparse-images.tex](exponential-orbits/sparse-images.tex). The general comparison and effectiveness also rely on OpenAI's December papers [Schanuel's conjecture, Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/paper.pdf) and [Effective Zilber–Pink for mixed Shimura varieties, Theorem 7.6 with Lemma 7.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf), including the stated real setting where required. The earlier public monograph's theorem on ordered power predicates is a proper special case.

No new Lean proof of this classification, full source-recovery theorem or general effectivity is claimed; the old Lean and release are unchanged. This is written research, with explicit dependencies, rather than an unconditional classical certification or a priority claim. The supplied original TeX and PDFs are byte-identical. One broader background pointer from the synchronization proof to a separate sign-word manuscript is not reproduced here; the adapted active-gradient estimate is written out locally.

Rebuild a paper from its directory using two pdfLaTeX passes. From the repository root, `sha256sum -c SHA256SUMS` verifies archive identity, not the theorems. A small exact [finite example check](check_finite_examples.js) accompanies the proof guide. It is not a general decision procedure.

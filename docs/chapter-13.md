# Chapter 13 coverage

Source: Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, pages 420–439.
Lean uses Mathlib's standard metric, uniform-space, and topology structures.

| Source | Lean coverage |
| --- | --- |
| 13.1.1, 13.1.4–5, 13.1.7–8 | Metric continuity, sequential and open-neighborhood criteria at a point, open and closed inverse images, composition, and squaring. |
| 13.2.1–3 | Product continuity in both directions, arithmetic at a point and on the whole domain, including division on the nonzero-denominator locus. |
| 13.3.1–2, 13.3.4–5 | Compact images, extrema and boundedness, the uniform epsilon–delta condition, and Heine–Cantor. Attainment requires a nonempty domain. |
| 13.4.3, 13.4.5–7 | Connected subspaces, characterization of nonempty real order intervals, connected images, and intermediate values in either endpoint order. |
| 13.5 | Standard Mathlib topology vocabulary. The formal results include topological inverse-image criteria, preservation of sequence limits, Hausdorff uniqueness, and a compact-closure implication. |

The primary module covers Exercises 13.1.1–7 (including counterexamples for composition and domain restriction), 13.2.1–5, 13.2.7 and 13.2.10–11, 13.3.1–5 (the affirmative implications) and the addition and subtraction part of 13.3.6, 13.4.1–10 (including the counterexample in 13.4.8), and parts of 13.5.2, 13.5.4, 13.5.10, 13.5.14–17.

## Scope still open

Remaining primary details include the Euclidean coordinate identification in 13.2.6, the sum-metric construction in 13.2.8, the two iterated real limsup and liminf statements in 13.2.9, the counterexample and remaining operations in 13.3.3 and 13.3.6, the clopen definition bridges and examples in 13.4.1–4, and the unlisted parts of the optional topology exercises. The topology subsection currently uses Mathlib definitions in place of reconstructing each topology from its open-set axioms.

The printed 13.5.6 and 13.5.7 require correction: infinite cofinite and uncountable cocountable spaces are not Hausdorff. The Lean theorem proves this for the infinite cofinite space. The unrestricted compact-to-sequentially-compact assertion in 13.5.9 is false. A compact metric space does satisfy the sequential assertion. In 13.5.5, intervals with endpoints in the space do not alone give neighborhoods of a least or greatest element; the standard order topology includes the corresponding rays.

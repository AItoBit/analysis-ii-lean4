# Chapter 18 · Lebesgue measure

The numbering follows Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, pp. 573–601. Lean uses finite coordinate types, and `ℝ≥0∞` represents nonnegative extended values. Mathlib gives `volume` on Borel sets and also evaluates its outer measure on arbitrary sets. `completedLebesgueMeasure` uses the completed σ-algebra. The theorem `completed_iff_caratheodory` relates that completion to the book’s splitting criterion for any σ-finite measure.

| Source | Lean coverage |
| --- | --- |
| 18.1.1 | Completed volume, outer volume agreement, unit normalization, translation invariance, and the σ-algebra and measure laws in the subsequent declarations. |
| 18.2.1, 18.2.5–7 | Open and closed boxes, finite and countable subadditivity, translation, and the product formula for both sorts of boxes. |
| 18.2.3–4 | The countable open-box covering infimum allows empty slots. Mathlib outer volume is bounded above by this infimum, with equality on open boxes. Equality on arbitrary sets and the other outer measure axioms for the covering infimum remain to be shown. |
| 18.3.1, 18.3.3 | An explicit rational-difference transversal proves countable nonadditivity and then failure of finite additivity. The construction is in `Chapter18/Vitali.lean`. |
| 18.4.1–2, 18.4.4–5 | Carathéodory criterion, coordinate half-spaces, completed Boolean operations and translation, measurable boxes and null subsets, and additivity after cutting by an arbitrary set. |
| 18.4.7–11 | Difference formula with a finite subtrahend, completed countable additivity and σ-algebra closure, rational-box representation of open sets, and the Borel property. The finite-subtrahend condition avoids the ambiguity of infinity minus infinity. |
| 18.5.1–8 | Measurability in Mathlib, continuity and measurable composition, the box and upper-ray criteria, coordinatewise measurability, truncations, and pointwise arithmetic. Mathlib’s division is total, which also gives the source statement where the denominator is nonzero. |
| 18.5.9–10 | Extended-real suprema, infima, limsup and liminf, and measurability of a pointwise real limit. Real and rational upper-threshold tests are equivalent to Mathlib’s extended-real measurability, with both infinite values included. |

| Exercises | Lean coverage |
| --- | --- |
| 18.2.1–3, 18.2.6 | Outer measure laws, product submultiplicativity, continuity from below and above, and uncountability of the real unit interval. |
| 18.2.4–5 | Cube and rectangular-box volume for Mathlib’s measure. Reconstruction of the formulas from a generic measure satisfying the stated axioms remains open in this development. |
| 18.4.1–3 | Splitting at a measurable coordinate half-space, using the general splitting theorem which also applies outside boxes and intervals. |
| 18.4.4, 18.4.6–8, 18.4.10 | Completed measurable-set laws, finite additivity after cutting, subtraction for nested sets with finite subtrahend, countable closure, and null subsets. |
| 18.4.5, 18.4.9 | Nonmeasurability of the completed-volume transversal and the full-area subset of the unit square with empty interior. |
| 18.5.1–5 | Box and ray tests, measurable coordinates, continuous composition, and preservation of almost-everywhere measurability under null modification. |

The primary Lean sources are [Chapter18.lean](../AnalysisII/Chapter18.lean) and [Vitali.lean](../AnalysisII/Chapter18/Vitali.lean). Quokka results are pending a separate comparison against the PDF and the compiled Lean statements.

# Chapter 19 · Lebesgue integration

The numbering follows Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, pp. 602–629. Mathlib uses `ℝ≥0∞` for the nonnegative integral and the Bochner integral for absolutely integrable real functions. Real-valued statements can be read with the completed measure from Chapter 18. Integrability permits modifying functions on null sets.

| Source | Lean coverage |
| --- | --- |
| 19.1.1–6, 19.1.9–10 | Simple function type, linear operations, finite expansion by disjoint value fibers, increasing simple approximation, formula for the integral, and weighted indicators. Positivity, zero detection, addition, scaling and monotonicity follow from the general nonnegative lemmas. |
| 19.2.1–2, 19.2.6 | Pointwise order and the lower integral as a supremum, zero criterion, scaling, order, almost-everywhere congruence, and restriction. |
| 19.2.9–11, 19.2.13–15 | Monotone convergence, addition, exchanging the integral with a countable nonnegative sum, Fatou, almost-everywhere finiteness, and first Borel–Cantelli. |
| 19.3.1–4 | Absolute integrability, signed parts, scaling, addition, monotonicity and congruence, and dominated convergence. |
| 19.3.5–6 | Integrability under pointwise upper and lower integrable brackets with arbitrarily small integral gaps. The proof uses measurable bounding sequences, a null difference, and almost-everywhere congruence. The upper and lower extrema are now defined in the extended reals. They agree for measurable integrable functions, and a common finite value implies integrability and identifies the integral. |
| 19.4.1 | Comparison in the step-function bracket formulation. The finite fiber sum and squeeze implication are proved for interval-restricted measure. The explicit reduction from the textbook’s partition-based Riemann definition to these hypotheses remains open. |
| 19.5.1 | Fubini with both almost-everywhere integrable section families and both iterated integrals, plus Tonelli for nonnegative functions. |

| Exercises | Lean coverage |
| --- | --- |
| 19.1.1–3 | Linear operations, fiber expansion, and approximation. |
| 19.2.1–3, 19.2.5–6 | Integral properties, superadditivity, exchanging the sum, almost-everywhere finiteness, and Borel–Cantelli. |
| 19.2.4 | Moving unit bumps have integral one and pointwise limit zero. The signed differences telescope to the initial bump, while each difference has integral zero. |
| 19.2.7–8 | The rational approximation estimates remain open. |
| 19.2.9 | A geometric bound on the nonnegative integrals implies pointwise convergence to zero off a measurable null set. |
| 19.2.10 | Egorov on finite measure spaces and a counterexample to its unrestricted real-line formulation. Indicators of `[n, ∞)` converge pointwise to zero. Uniform convergence off an exceptional set would force that set to contain a ray of infinite length. |
| 19.2.11 | The diagonal indicator has sum one in every row and tends to zero down every column. |
| 19.3.1–3 | The absolute-integral bound, the signed integral laws, and almost-everywhere equality of ordered functions with equal integrals. |

The primary source is [Chapter19.lean](../AnalysisII/Chapter19.lean). Quokka results are pending a separate comparison against the PDF and the compiled Lean statements.

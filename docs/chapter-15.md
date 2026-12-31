# Chapter 15 · Power series

Source: Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, chapter 15,
pages 474–509. The [Lean module](../AnalysisII/Chapter15.lean) uses real scalar
coefficients and Mathlib's formal multilinear series for convergence radius.
The various textbook notions of sums use Mathlib's `HasSum`, except for
Abel's theorem and summation by parts, where conditional convergence is
expressed as the limit of the natural-order partial sums.

| Source | Lean coverage | Open details |
| --- | --- | --- |
| 15.1.1–15.1.6, Exercise 15.1.1 | `powerSeriesRadius`, `powerSeries_not_summable`, `powerSeries_summable_norm`, `powerSeries_uniformlyOn`, `powerSeries_derivative_onBall`, `powerSeries_derivative_uniformlyOn`, `powerSeries_intervalIntegral` | The coefficient-root formula for the radius and the boundary examples of Exercise 15.1.2. The integration result uses Mathlib's interval integral and a closed interval in a strictly smaller ball. |
| 15.2.6–15.2.12 | `analytic_smooth_at`, `powerSeries_taylor_coefficients`, `powerSeries_coefficients_unique` | The explicit shifted coefficient formula for arbitrary iterated derivatives throughout the interval, and the standalone examples and exercises of §15.2. |
| 15.3.1–15.3.2, Exercise 15.3.1 | `abel_limit`, `abel_limit_right`, `abel_limit_left`, `summation_by_parts_finite`, `summation_by_parts` | The endpoint declarations use one-sided neighborhoods, which suffice for limits through the open convergence interval. |
| 15.4.1 | `coefficient_mul` and `scalar_powerSeries_product` | The scalar theorem gives the Cauchy-product identity whenever both evaluation series are absolutely summable. The local analyticity of the product is available through Mathlib's analytic multiplication API. |
| 15.5.2, 15.5.4, 15.5.6 | Real exponential series, absolute convergence and analyticity, derivative and interval integral, addition, negation, positivity, strict monotonicity and the base-(e) identity. Logarithmic derivative and integral, multiplication, inversion, powers and the series at one. | Exercises 15.5.2 and 15.5.9, the alternating-harmonic example, and the exact radius of the logarithm series. |
| 15.6.1–15.6.15 | Mathlib `ℂ` and its algebraic, metric and topological instances. Explicit coordinate reconstruction and uniqueness, multiplicativity and the triangle inequality for the norm, convergence of both coordinates, and the complex exponential series and addition law. | The entire axiom-by-axiom construction, complete norm and conjugation identities, all complex limit laws as a combined declaration, and the unsupported exercises. |
| 15.7.2–15.7.5 | Square identity, both derivatives, parity, addition and initial values, Euler's formula, a positive zero of sine, the shift by π, periodicity and both zero-set characterizations. | The unit-circle angle exercise, the remaining exercises in §15.7. |

The chapter is a Lean companion with partial coverage. Some proofs use
Mathlib lemmas directly and others translate the chapter's statements to
Mathlib conventions.

The follow-up proves exponential domination over powers, joint continuity of real powers on positive bases, the least positive zero characterization of π, principal polar existence and uniqueness, polar equality modulo a period, de Moivre’s identities, and the principal tangent and arctangent calculus. The other inventory gaps remain open.

Exercise 15.5.7 gives the positive solutions of the exponential differential equation. Exercise 15.7.9 gives the arctangent series, the Leibniz series in natural order, and the requested bounds on π. Exercise 15.5.4 proves that the glued exponential is smooth and flat at zero and is not analytic there.

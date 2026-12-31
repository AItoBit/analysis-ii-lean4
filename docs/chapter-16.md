# Chapter 16 · Fourier series

Source: Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, chapter 16,
pages 510–532. The [Lean module](../AnalysisII/Chapter16.lean) uses
`AddCircle T` and normalized Haar measure of mass one. At period one this
is the normalization in the source. The definition `circleInner f g` is
linear in the first input, like the source, so its Lean comparison uses
`⟪circleToL2 g, circleToL2 f⟫_ℂ` with the inputs reversed.

| Source | Lean coverage | Open details |
| --- | --- | --- |
| 16.1.1, 16.1.5, Exercises 16.1.1–3 | `continuous_periodic_lift`, `integer_fractional_decomposition`, supremum bound, continuity of uniform limits, and completeness in the sup norm. Continuous map instances give the algebra operations on the circle. | The printed examples as separate declarations. |
| 16.2.1, 16.2.5, 16.2.7, Exercises 16.2.1–4 | `circleInner`, `circleToL2`, the Haar (L^2) comparison, conjugate symmetry, nondegeneracy, additivity and the two scalar laws, Cauchy–Schwarz, Pythagoras, triangle inequality, homogeneity and the sup-norm bound. The (L^2) embedding is used to establish the metric facts. | Examples and the explicit sequence/convergence exercises 16.2.5–6. |
| 16.3.1–16.3.7, Exercises 16.3.1–3 | Character formula and product, trigonometric star subalgebra, `characters_orthonormal`, `finite_fourier_coefficient` in Haar (L^2), and `circle_coefficient_interval`. | The printed examples outside the finite coefficient theorem. |
| 16.4.1, 16.4.2, 16.4.4, Exercise 16.4.2 | Sup-norm trigonometric approximation, definition of normalized-Haar convolution, continuity, commutativity, additivity, homogeneity and the character eigenvalue formula. | The periodic approximation-to-the-identity definition and construction in 16.4.5–6, and Exercise 16.4.3. |
| 16.5.1, 16.5.3, 16.5.4 | Actual convergence of symmetric integer partial sums in Haar (L^2), actual convergence in the supremum norm under absolute coefficient summability, and Parseval for continuous maps. These results already apply at all positive periods. | Separate reformulation of the limits in Exercise 16.5.6 as interval integrals. |
| Exercises 16.5.1–5 | `basel_series` and `fourth_power_series` give 16.5.2(b,c), `periodicConvolution_character` gives the character case of 16.5.3, `lifted_character_deriv` gives the coefficient multiplier for a character, and `circle_parseval_pair` gives 16.5.5. | The sine/cosine expansion, the uniform Fourier expansion of the periodized quadratic, and the derivative identity for arbitrary differentiable periodic functions. |

The chapter is a Lean companion with partial coverage. Mathlib's Haar
(L^2) and continuous map norms carry the metric copies of the textbook spaces.

The follow-up proves unique descent of continuous periodic maps, vanishing of compactly supported functions with a positive period, and the general convolution formula for Fourier coefficients. The other inventory gaps remain open.

The finite coefficient theorem works on continuous trigonometric polynomials, including frequencies outside the support. Convolution against a finite trigonometric polynomial multiplies its coefficients by the corresponding coefficients of the other factor.

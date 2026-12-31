# Chapter 17 · Several-variable differential calculus

Source: Terence Tao, *Analysis II*, Hindustan Book Agency, 2006, printed pages 533–572.

| Source | Lean coverage |
| --- | --- |
| 17.1.13, 17.1.16 | Unique matrix representation of finite-coordinate linear maps and the multiplication/composition rule |
| 17.2.1, 17.2.2, 17.2.4 | Within-subset real slope criterion, Mathlib's Fréchet derivative, uniqueness at interior points |
| 17.3.1, 17.3.5, 17.3.7 | Directional derivative as differentiation along a line, and coordinate basis partials |
| 17.4.1 | Fréchet chain rule |
| 17.5.1, 17.5.4 | Twice continuous differentiability and symmetry of the second Fréchet derivative |
| 17.6.1, 17.6.3, 17.6.4, 17.6.6 | Contractions, the unique fixed point, convergence of iterates, and injectivity and the half-radius image bound for the identity perturbation |
| 17.7.1, 17.7.2 | Positive lower bound for invertible linear maps and the continuously differentiable inverse function theorem with the derivative of the inverse |
| 17.8.1 | Implicit function theorem as an equality of germs of the level set and a graph, with the point value and derivative formula |

Exercises addressed include 17.1.3–4, 17.2.1–2, 17.3.1, 17.3.4 (including the open connected variant), 17.4.2–5, 17.6.6–8, and 17.7.2–3. The length derivative works in arbitrary real inner-product spaces, and the quotient rule assumes a nonzero denominator at the point.

The implicit graph construction assumes a continuous linear equivalence for the second partial derivative. For a real-valued scalar second coordinate, the source's nonzero partial derivative provides such an equivalence by multiplication. The proof gives the local graph in neighborhood-filter form, with derivative `-B⁻¹ ∘ A`.

The sufficient criterion based on continuous coordinate partial derivatives (17.3.8), the explicit counterexamples in 17.5.1 and 17.7.1, and exercises not listed above remain open in this PR. Illustrative computations and the construction of the underlying vector-space structures are represented only where they are used by the named results.

The PDF was submitted to Quokka for extraction. Quokka's generated proofs, when available, need their own source alignment and local Lean verification.

The follow-up proves the derivative-to-Lipschitz bound on a closed interval, its converse at interior points, and strict distance decrease when the derivative is pointwise smaller than one in modulus. It also gives half the absolute value as a strict contraction that is nondifferentiable at zero. Exercise 17.3.3 gives the textbook function with all line derivatives at the origin and no Fréchet derivative, since its line derivatives are not additive. The continuous-partials criterion and the other inventory gaps remain open.

# Coverage by section

Section numbers refer to the 2006 edition. A listed declaration means that the
section has an initial Lean result. The inventory is open for every section;
complete coverage would also require the remaining definitions, claims and exercises.
Several initial results use Mathlib variants of the source statements.

| Section | Topic | Current Lean declarations |
| --- | --- | --- |
| [12.1](AnalysisII/Chapter12.lean) | Metric spaces and convergence | `tendsto_iff_eventually_dist`, `limit_unique` |
| [12.2](AnalysisII/Chapter12.lean) | Metric topology | `open_iff_contains_ball` |
| [12.3](AnalysisII/Chapter12.lean) | Subspaces | `relative_open_iff` |
| [12.4](AnalysisII/Chapter12.lean) | Cauchy sequences and completeness | `cauchy_converges`, `subsequence_preserves_limit` |
| [12.5](AnalysisII/Chapter12.lean) | Compactness | `compact_subsequence`, `real_compact_iff_closed_bounded`, `euclidean_heine_borel` |
| [13.1](AnalysisII/Chapter13.lean) | Continuity | `continuous_iff_epsilon_delta` |
| [13.2](AnalysisII/Chapter13.lean) | Products | `continuous_pair` |
| [13.3](AnalysisII/Chapter13.lean) | Compactness and extrema | `compact_image`, `uniform_continuity_on_compact` |
| [13.4](AnalysisII/Chapter13.lean) | Connectedness | `connected_image` |
| [13.5](AnalysisII/Chapter13.lean) | General topology | `continuous_iff_open_preimages` |
| [14.1](AnalysisII/Chapter14.lean) | Limits of functions | Open |
| [14.2](AnalysisII/Chapter14.lean) | Pointwise and uniform convergence | `uniform_implies_pointwise` |
| [14.3](AnalysisII/Chapter14.lean) | Continuity of limits | `continuous_uniform_limit` |
| [14.4](AnalysisII/Chapter14.lean) | Supremum metric and completeness | Open |
| [14.5](AnalysisII/Chapter14.lean) | The M-test | `weierstrass_m_test` |
| [14.6](AnalysisII/Chapter14.lean) | Integration of limits | Open |
| [14.7](AnalysisII/Chapter14.lean) | Differentiation of limits | Open |
| [14.8](AnalysisII/Chapter14.lean) | Polynomial approximation | `weierstrass_approximation` |
| [15.1](AnalysisII/Chapter15.lean) | Formal series and radius | Open |
| [15.2](AnalysisII/Chapter15.lean) | Real analyticity | `geometric_power_series` |
| [15.3](AnalysisII/Chapter15.lean) | Abel limit | `abel_limit` |
| [15.4](AnalysisII/Chapter15.lean) | Cauchy products | `coefficient_mul` |
| [15.5](AnalysisII/Chapter15.lean) | Exponential and logarithm | `exponential_series`, `exponential_of_log` |
| [15.6](AnalysisII/Chapter15.lean) | Complex numbers | `complex_modulus_mul` |
| [15.7](AnalysisII/Chapter15.lean) | Trigonometry | `sin_cos_identity` |
| [16.1](AnalysisII/Chapter16.lean) | Periodicity | Open |
| [16.2](AnalysisII/Chapter16.lean) | Inner products | Open |
| [16.3](AnalysisII/Chapter16.lean) | Fourier characters and polynomials | `fourier_monomial_mul` |
| [16.4](AnalysisII/Chapter16.lean) | Periodic convolution | Open |
| [16.5](AnalysisII/Chapter16.lean) | Fourier inversion and Parseval | `fourier_inversion_l2`, `parseval`, `fourier_inversion_pointwise` |
| [17.1](AnalysisII/Chapter17.lean) | Linear transformations | Open |
| [17.2](AnalysisII/Chapter17.lean) | Fréchet derivatives | `derivative_of_linear` |
| [17.3](AnalysisII/Chapter17.lean) | Partial and directional derivatives | Open |
| [17.4](AnalysisII/Chapter17.lean) | Chain rule | `chain_rule` |
| [17.5](AnalysisII/Chapter17.lean) | Clairaut symmetry | Open |
| [17.6](AnalysisII/Chapter17.lean) | Contraction theorem | `banach_fixed_point` |
| [17.7](AnalysisII/Chapter17.lean) | Local inversion | `local_inverse_derivative` |
| [17.8](AnalysisII/Chapter17.lean) | Implicit functions | Open |
| [18.1](AnalysisII/Chapter18.lean) | Lebesgue measure and boxes | `lebesgue_measure_interval` |
| [18.2](AnalysisII/Chapter18.lean) | Outer measure | `outer_measure_iUnion` |
| [18.3](AnalysisII/Chapter18.lean) | Failure of additivity | Open |
| [18.4](AnalysisII/Chapter18.lean) | Measurable sets | `measure_iUnion_disjoint` |
| [18.5](AnalysisII/Chapter18.lean) | Measurable functions | `measurable_of_continuous` |
| [19.1](AnalysisII/Chapter19.lean) | Simple functions | Open |
| [19.2](AnalysisII/Chapter19.lean) | Nonnegative integration | `monotone_convergence` |
| [19.3](AnalysisII/Chapter19.lean) | Absolute integrability | `integral_add_of_integrable`, `dominated_convergence` |
| [19.4](AnalysisII/Chapter19.lean) | Riemann comparison | Open |
| [19.5](AnalysisII/Chapter19.lean) | Product integration | `tonelli`, `fubini` |

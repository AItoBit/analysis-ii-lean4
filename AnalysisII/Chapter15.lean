import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.PowerSeries.Basic

open Filter
open scoped BigOperators Topology

namespace AnalysisII.Chapter15

/-- §15.2. The real geometric power series on the open unit interval. -/
theorem geometric_power_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ :=
  hasSum_geometric_of_abs_lt_one hx

/-- §15.4. The coefficients of a product are given by the Cauchy convolution. -/
theorem coefficient_mul {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff R n (f * g) =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff R p.1 f * PowerSeries.coeff R p.2 g :=
  PowerSeries.coeff_mul n f g

/-- §15.5. The exponential function admits its usual Taylor expansion. -/
theorem exponential_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

/-- §15.7. The square identity for the real trigonometric functions. -/
theorem sin_cos_identity (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq x

/-- §15.3. Abel's limit theorem, normalized to the endpoint 1. -/
theorem abel_limit {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 L) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha

/-- §15.5. Logarithm inverts the exponential on positive inputs. -/
theorem exponential_of_log {x : ℝ} (hx : 0 < x) : Real.exp (Real.log x) = x :=
  Real.exp_log hx

/-- §15.6. Complex modulus is multiplicative. -/
theorem complex_modulus_mul (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ :=
  norm_mul z w

end AnalysisII.Chapter15

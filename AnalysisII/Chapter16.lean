import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory
open scoped BigOperators

namespace AnalysisII.Chapter16

variable {T : ℝ}

/-- §16.3. Multiplication of Fourier monomials adds their integer frequencies. -/
theorem fourier_monomial_mul (m n : ℤ) (x : AddCircle T) :
    fourier (m + n) x = fourier m x * fourier n x :=
  fourier_add

/-- §16.5. Fourier inversion in the Hilbert space on the circle. -/
theorem fourier_inversion_l2 [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourierLp 2 n) f :=
  hasSum_fourier_series_L2 f

/-- §16.5. Parseval's identity with normalized Haar measure. -/
theorem parseval [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 =
      ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

/-- §16.5. Summable Fourier coefficients yield pointwise inversion for continuous functions. -/
theorem fourier_inversion_pointwise [Fact (0 < T)]
    (f : ContinuousMap (AddCircle T) ℂ) (hf : Summable (fourierCoeff f)) (x : AddCircle T) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourier n x) (f x) :=
  has_pointwise_sum_fourier_series_of_summable hf x

end AnalysisII.Chapter16

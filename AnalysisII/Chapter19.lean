import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open Filter MeasureTheory
open scoped ENNReal Topology

namespace AnalysisII.Chapter19

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- §19.2. The monotone convergence theorem for measurable nonnegative functions. -/
theorem monotone_convergence {f : ℕ → X → ℝ≥0∞}
    (hm : ∀ n, Measurable (f n)) (h : Monotone f) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup hm h

/-- §19.3. Linearity of integration for a sum of absolutely integrable real functions. -/
theorem integral_add_of_integrable {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

/-- §19.5. Tonelli for nonnegative functions on a product space. -/
theorem tonelli {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  lintegral_prod f hf.aemeasurable

/-- §19.5. Fubini for absolutely integrable real functions on a product space. -/
theorem fubini {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

/-- §19.3. An integrable bound permits passing the limit through the integral. -/
theorem dominated_convergence {F : ℕ → X → ℝ} {f bound : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence bound hm hb hbound h

end AnalysisII.Chapter19

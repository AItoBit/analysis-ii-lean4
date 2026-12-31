import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.MetricSpace.Contracting

open Filter
open scoped Topology NNReal

namespace AnalysisII.Chapter17

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- §17.2. A continuous linear map is its own Fréchet derivative. -/
theorem derivative_of_linear (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt L L x :=
  L.hasFDerivAt

/-- §17.4. The chain rule for Fréchet derivatives. -/
theorem chain_rule {f : E → F} {g : F → G} {x : E}
    {df : E →L[ℝ] F} {dg : F →L[ℝ] G}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg (f x)) :
    HasFDerivAt (g ∘ f) (dg.comp df) x :=
  hg.comp x hf

/-- §17.6. A contraction of a nonempty complete metric space has a unique fixed point. -/
theorem banach_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) :
    ∃! x, f x = x :=
  ⟨ContractingWith.fixedPoint f hf, hf.fixedPoint_isFixedPt, fun _ hx => hf.fixedPoint_unique hx⟩

/-- §17.7. The local inverse has the inverse linear map as strict derivative. -/
theorem local_inverse_derivative [CompleteSpace E] {f : E → F} {x : E}
    {L : E ≃L[ℝ] F} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) x) :
    HasStrictFDerivAt (h.localInverse f L x) (L.symm : F →L[ℝ] E) (f x) :=
  h.to_localInverse

end AnalysisII.Chapter17

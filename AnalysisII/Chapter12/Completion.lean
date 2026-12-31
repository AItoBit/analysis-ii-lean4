import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Sequences

open Filter Set
open scoped Topology

namespace AnalysisII.Chapter12

variable {X : Type*} [MetricSpace X]

/-- Exercise 12.4.8. The limit in the completion assigned to a Cauchy sequence. -/
noncomputable def formalLimit (u : ℕ → X) : UniformSpace.Completion X :=
  letI : Nonempty (UniformSpace.Completion X) := ⟨(u 0 : UniformSpace.Completion X)⟩
  limUnder atTop (fun n => (u n : UniformSpace.Completion X))

/-- The embedded Cauchy sequence converges to its assigned limit. -/
theorem tendsto_formalLimit {u : ℕ → X} (hu : CauchySeq u) :
    Tendsto (fun n => (u n : UniformSpace.Completion X)) atTop (𝓝 (formalLimit u)) := by
  letI : Nonempty (UniformSpace.Completion X) := ⟨(u 0 : UniformSpace.Completion X)⟩
  exact (UniformSpace.Completion.coe_isometry.uniformContinuous.comp_cauchySeq hu).tendsto_limUnder

/-- Exercise 12.4.8(b). Distances between representatives converge to the distance of their limits. -/
theorem tendsto_dist_formalLimit {u v : ℕ → X} (hu : CauchySeq u) (hv : CauchySeq v) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist (formalLimit u) (formalLimit v))) := by
  simpa only [UniformSpace.Completion.dist_eq] using
    (tendsto_formalLimit hu).dist (tendsto_formalLimit hv)

/-- Exercise 12.4.8(a,b). Equivalence of representatives is equality of their limits. -/
theorem formalLimit_eq_iff {u v : ℕ → X} (hu : CauchySeq u) (hv : CauchySeq v) :
    formalLimit u = formalLimit v ↔ Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0) := by
  constructor
  · intro h
    simpa [h] using tendsto_dist_formalLimit hu hv
  · intro h
    exact dist_eq_zero.1 (tendsto_nhds_unique (tendsto_dist_formalLimit hu hv) h)

/-- Exercise 12.4.8(e). Every point of the completion has a Cauchy sequence representative. -/
theorem formalLimit_surjective (x : UniformSpace.Completion X) :
    ∃ u : ℕ → X, CauchySeq u ∧ formalLimit u = x := by
  classical
  have hx := UniformSpace.Completion.denseRange_coe x
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose u hu using hv
  have hlim' : Tendsto (fun n => (u n : UniformSpace.Completion X)) atTop (𝓝 x) := by
    simpa only [hu] using hlim
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim'.cauchySeq ε hε
    exact ⟨N, fun j hj k hk => by simpa only [UniformSpace.Completion.dist_eq] using hN j hj k hk⟩
  letI : Nonempty (UniformSpace.Completion X) := ⟨(u 0 : UniformSpace.Completion X)⟩
  exact ⟨u, hc, hlim'.limUnder_eq⟩

/-- Exercise 12.4.8(f). For an original convergent sequence, formal and actual limits agree. -/
theorem formalLimit_agrees {u : ℕ → X} {x : X} (h : Tendsto u atTop (𝓝 x)) :
    formalLimit u = (x : UniformSpace.Completion X) := by
  letI : Nonempty (UniformSpace.Completion X) := ⟨(u 0 : UniformSpace.Completion X)⟩
  exact (UniformSpace.Completion.coe_isometry.continuous.tendsto x |>.comp h).limUnder_eq

end AnalysisII.Chapter12

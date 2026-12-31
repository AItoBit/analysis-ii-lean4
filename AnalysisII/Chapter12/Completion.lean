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

/-- Cauchy representatives for the sequence construction in Exercise 12.4.8. -/
def CauchyRepresentative (X : Type*) [MetricSpace X] := {u : ℕ → X // CauchySeq u}

/-- The equivalence relation defined by a vanishing distance between representatives. -/
def cauchyRepresentativeSetoid (X : Type*) [MetricSpace X] :
    Setoid (CauchyRepresentative X) where
  r u v := Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 0)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact (formalLimit_eq_iff u.property u.property).1 rfl
    · intro u v huv
      exact (formalLimit_eq_iff v.property u.property).1
        ((formalLimit_eq_iff u.property v.property).2 huv).symm
    · intro u v w huv hvw
      exact (formalLimit_eq_iff u.property w.property).1
        (((formalLimit_eq_iff u.property v.property).2 huv).trans
          ((formalLimit_eq_iff v.property w.property).2 hvw))

/-- The completion presented as equivalence classes of Cauchy sequences. -/
def SequenceCompletion (X : Type*) [MetricSpace X] :=
  Quotient (cauchyRepresentativeSetoid X)

/-- The map from the quotient to Mathlib's completion. -/
noncomputable def sequenceCompletionMap : SequenceCompletion X → UniformSpace.Completion X :=
  Quotient.lift (fun u : CauchyRepresentative X => formalLimit u.val) (fun u v huv =>
    (formalLimit_eq_iff u.property v.property).2 huv)

theorem sequenceCompletionMap_bijective : Function.Bijective (@sequenceCompletionMap X _) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro u v h
    exact Quotient.sound ((formalLimit_eq_iff u.property v.property).1 h)
  · intro x
    obtain ⟨u, hu, he⟩ := formalLimit_surjective x
    exact ⟨⟦⟨u, hu⟩⟧, he⟩

noncomputable instance : MetricSpace (SequenceCompletion X) :=
  MetricSpace.induced sequenceCompletionMap sequenceCompletionMap_bijective.1 inferInstance

/-- 12.4.8(b). On representatives the quotient distance is the limit of termwise distances. -/
theorem tendsto_sequenceCompletion_dist (u v : CauchyRepresentative X) :
    Tendsto (fun n => dist (u.val n) (v.val n)) atTop
      (𝓝 (@dist (SequenceCompletion X) _ ⟦u⟧ ⟦v⟧)) :=
  tendsto_dist_formalLimit u.property v.property

/-- The two models of the completion are isometrically equivalent. -/
noncomputable def sequenceCompletionIsometry : SequenceCompletion X ≃ᵢ UniformSpace.Completion X :=
  { Equiv.ofBijective sequenceCompletionMap sequenceCompletionMap_bijective with
    isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }

instance : CompleteSpace (SequenceCompletion X) :=
  sequenceCompletionIsometry.completeSpace

/-- The original metric space embeds by taking constant Cauchy sequences. -/
def sequenceCompletionCoe (x : X) : SequenceCompletion X :=
  ⟦⟨fun _ => x, tendsto_const_nhds.cauchySeq⟩⟧

/-- 12.4.8(d). The embedding preserves distances. -/
theorem sequenceCompletionCoe_isometry : Isometry (@sequenceCompletionCoe X _) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (formalLimit fun _ => x) (formalLimit fun _ => y) = dist x y
  rw [formalLimit_agrees tendsto_const_nhds, formalLimit_agrees tendsto_const_nhds,
    UniformSpace.Completion.dist_eq]

/-- 12.4.8(e). The embedded original space is dense in the quotient model. -/
theorem sequenceCompletionCoe_dense : DenseRange (@sequenceCompletionCoe X _) := by
  let e := sequenceCompletionIsometry (X := X)
  have he (x : X) : e (sequenceCompletionCoe x) = (x : UniformSpace.Completion X) :=
    formalLimit_agrees tendsto_const_nhds
  have hd : DenseRange (fun x : X => e (sequenceCompletionCoe x)) := by
    simpa only [he] using (UniformSpace.Completion.denseRange_coe (α := X))
  intro q
  exact e.isometry.isEmbedding.closure_eq_preimage_closure_image _ ▸ by
    rw [← Set.range_comp']
    exact hd (e q)

end AnalysisII.Chapter12

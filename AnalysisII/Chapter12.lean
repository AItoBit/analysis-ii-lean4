import AnalysisII.Chapter12.Examples
import AnalysisII.Chapter12.MetricAxioms
import AnalysisII.Chapter12.SequenceSpaces
import AnalysisII.Chapter12.Completion
import AnalysisII.Chapter12.Models
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

namespace AnalysisII.Chapter12

universe u

variable {X : Type u} [MetricSpace X]

/-- §12.1. The epsilon characterization of convergence. -/
theorem tendsto_iff_eventually_dist {u : ℕ → X} {x : X} :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (u n) x < ε :=
  Metric.tendsto_atTop

/-- §12.2. An open set contains a ball about each of its points. -/
theorem open_iff_contains_ball {s : Set X} :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, Metric.ball x r ⊆ s :=
  Metric.isOpen_iff

/-- §12.3. Relative openness is characterized by an ambient open set. -/
theorem relative_open_iff (s : Set X) (t : Set s) :
    IsOpen t ↔ ∃ u : Set X, IsOpen u ∧ (Subtype.val ⁻¹' u : Set s) = t :=
  isOpen_induced_iff

/-- §12.4. A Cauchy sequence in a complete metric space converges. -/
theorem cauchy_converges [CompleteSpace X] {u : ℕ → X} (hu : CauchySeq u) :
    ∃ x : X, Tendsto u atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete hu

/-- §12.5. Every sequence in a compact metric set has a subsequence converging in the set. -/
theorem compact_subsequence {s : Set X} (hs : IsCompact s) {u : ℕ → X}
    (hu : ∀ n, u n ∈ s) :
    ∃ x ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  hs.isSeqCompact hu

/-- §12.5. Heine–Borel on the real line. -/
theorem real_compact_iff_closed_bounded (s : Set ℝ) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- §12.1. A sequence has at most one limit in a metric space. -/
theorem limit_unique {u : ℕ → X} {x y : X}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique hx hy

/-- §12.4. Subsequences preserve the limit. -/
theorem subsequence_preserves_limit {u : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 x)) (hφ : StrictMono φ) :
    Tendsto (u ∘ φ) atTop (𝓝 x) :=
  hu.comp hφ.tendsto_atTop

/-- §12.5. The Euclidean-space form of Heine–Borel. -/
theorem euclidean_heine_borel (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- 12.1.1 and Exercise 12.1.1, in arbitrary metric spaces. -/
theorem tendsto_iff_dist_to_zero {u : ℕ → X} {x : X} :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n => dist (u n) x) atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

/-- 12.1.2. The four metric axioms in the form used in the text. -/
theorem metric_axioms :
    (∀ x : X, dist x x = 0) ∧ (∀ x y : X, x ≠ y → 0 < dist x y) ∧
    (∀ x y : X, dist x y = dist y x) ∧
    (∀ x y z : X, dist x z ≤ dist x y + dist y z) :=
  ⟨dist_self, fun _ _ h => dist_pos.mpr h, dist_comm, dist_triangle⟩

/-- 12.1.4 and Exercise 12.1.2. -/
theorem real_dist_eq_abs (x y : ℝ) : dist x y = |x - y| :=
  Real.dist_eq x y

/-- 12.1.5 and Exercise 12.1.4. The subtype inherits the ambient distance. -/
theorem subtype_distance {s : Set X} (x y : s) : dist x y = dist (x : X) (y : X) :=
  rfl

/-- Exercise 12.1.16. Distance is preserved under taking simultaneous limits. -/
theorem tendsto_dist_of_tendsto {u v : ℕ → X} {x y : X}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist x y)) :=
  hu.dist hv

/-- 12.2.1. Membership in an open ball. -/
theorem mem_open_ball {x y : X} {r : ℝ} :
    y ∈ Metric.ball x r ↔ dist y x < r :=
  Iff.rfl

/-- 12.2.3. On the real line a ball is an open interval. -/
theorem real_ball_eq_interval (x r : ℝ) : Metric.ball x r = Ioo (x - r) (x + r) :=
  Real.ball_eq_Ioo x r

/-- 12.2.5. Interior points admit a ball contained in the set. -/
theorem mem_interior_iff_ball {s : Set X} {x : X} :
    x ∈ interior s ↔ ∃ r > 0, Metric.ball x r ⊆ s :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff

/-- 12.2.5. A boundary point is neither interior nor exterior. -/
theorem mem_boundary_iff {s : Set X} {x : X} :
    x ∈ frontier s ↔ x ∉ interior s ∧ x ∉ interior sᶜ := by
  rw [frontier_eq_inter_compl_interior]
  rfl

/-- 12.2.9. Every ball about an adherent point meets the set. -/
theorem adherent_iff_ball_meets {s : Set X} {x : X} :
    x ∈ closure s ↔ ∀ r > 0, (Metric.ball x r ∩ s).Nonempty := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hxy⟩ := h r hr
    exact ⟨y, by simpa [Metric.mem_ball, dist_comm] using hxy, hy⟩
  · intro h r hr
    obtain ⟨y, hyb, hys⟩ := h r hr
    exact ⟨y, hys, by simpa [Metric.mem_ball, dist_comm] using hyb⟩

/-- 12.2.10(a,b). -/
theorem adherent_iff_interior_or_boundary {s : Set X} {x : X} :
    x ∈ closure s ↔ x ∈ interior s ∨ x ∈ frontier s := by
  rw [closure_eq_interior_union_frontier]
  rfl

/-- 12.2.10(a,c) and Exercise 12.2.2. -/
theorem adherent_iff_seq_limit {s : Set X} {x : X} :
    x ∈ closure s ↔ ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit

/-- 12.2.11. The closure admits both descriptions in the corollary. -/
theorem closure_descriptions (s : Set X) :
    closure s = interior s ∪ frontier s ∧ closure s = (interior sᶜ)ᶜ :=
  ⟨closure_eq_interior_union_frontier s, closure_eq_compl_interior_compl⟩

/-- 12.2.12 and 12.2.15(a). -/
theorem open_iff_no_boundary_points (s : Set X) : IsOpen s ↔ Disjoint (frontier s) s := by
  constructor
  · intro hs
    refine disjoint_left.2 fun x hxf hxs => ?_
    exact (mem_boundary_iff.1 hxf).1 (hs.interior_eq.symm ▸ hxs)
  · intro h
    have he : interior s = s := by
      rw [← self_diff_frontier]
      exact subset_antisymm diff_subset (fun x hx => ⟨hx, fun hf => disjoint_left.1 h hf hx⟩)
    rw [← he]
    exact isOpen_interior

/-- 12.2.12. A set is closed exactly when it contains its boundary. -/
theorem closed_iff_contains_boundary (s : Set X) : IsClosed s ↔ frontier s ⊆ s := by
  constructor
  · intro hs
    exact frontier_subset_closure.trans (closure_minimal (subset_rfl) hs)
  · intro hs
    apply isClosed_of_closure_subset
    rw [closure_eq_interior_union_frontier]
    exact union_subset interior_subset hs

/-- 12.2.15(b). Sequential closure is closure in a metric space. -/
theorem closed_iff_seq_closed (s : Set X) :
    IsClosed s ↔ ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ s) → Tendsto u atTop (𝓝 x) → x ∈ s := by
  constructor
  · intro hs u x hu hlim
    exact hs.mem_of_tendsto hlim (Eventually.of_forall hu)
  · intro hs
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨u, hu, hlim⟩ := adherent_iff_seq_limit.1 hx
    exact hs u x hu hlim

/-- 12.2.15(c–e). -/
theorem ball_singleton_complement_properties (x : X) (r : ℝ) (s : Set X) :
    IsOpen (Metric.ball x r) ∧ IsClosed (Metric.closedBall x r) ∧
    IsClosed ({x} : Set X) ∧ (IsOpen s ↔ IsClosed sᶜ) :=
  ⟨Metric.isOpen_ball, Metric.isClosed_closedBall, isClosed_singleton, isClosed_compl_iff.symm⟩

/-- 12.2.15(f,g). The four union and intersection rules. -/
theorem open_closed_family_rules {ι : Type*} (s : ι → Set X) (t : Finset ι) :
    ((∀ i ∈ t, IsOpen (s i)) → IsOpen (⋂ i ∈ t, s i)) ∧
    ((∀ i ∈ t, IsClosed (s i)) → IsClosed (⋃ i ∈ t, s i)) ∧
    ((∀ i, IsOpen (s i)) → IsOpen (⋃ i, s i)) ∧
    ((∀ i, IsClosed (s i)) → IsClosed (⋂ i, s i)) :=
  ⟨fun h => t.finite_toSet.isOpen_biInter h, fun h => t.finite_toSet.isClosed_biUnion h,
    isOpen_iUnion, isClosed_iInter⟩

/-- 12.2.15(h). The interior and closure have their respective extremal properties. -/
theorem interior_closure_extremal (s : Set X) :
    IsOpen (interior s) ∧ (∀ u ⊆ s, IsOpen u → u ⊆ interior s) ∧
    IsClosed (closure s) ∧ (∀ u, s ⊆ u → IsClosed u → closure s ⊆ u) :=
  ⟨isOpen_interior, fun _ h hu => interior_maximal h hu, isClosed_closure,
    fun _ h hu => closure_minimal h hu⟩

/-- Exercise 12.2.4(a). -/
theorem open_ball_subset_closed (x : X) (r : ℝ) : Metric.ball x r ⊆ Metric.closedBall x r :=
  Metric.ball_subset_closedBall

/-- Exercise 12.2.4(b). The endpoint witnesses that the balls differ. -/
theorem real_open_ball_ne_closed : Metric.ball (0 : ℝ) 1 ≠ Metric.closedBall 0 1 := by
  intro h
  have hc : (1 : ℝ) ∈ Metric.closedBall 0 1 := by norm_num [Metric.mem_closedBall, Real.dist_eq]
  have ho : (1 : ℝ) ∈ Metric.ball 0 1 := h ▸ hc
  norm_num [Metric.mem_ball, Real.dist_eq] at ho

/-- 12.3.4(b) and Exercise 12.3.1. -/
theorem relative_closed_iff (s : Set X) (t : Set s) :
    IsClosed t ↔ ∃ u : Set X, IsClosed u ∧ (Subtype.val ⁻¹' u : Set s) = t :=
  isClosed_induced_iff

/-- 12.4.4. The book's non-strict distance criterion for a sequence limit point. -/
theorem sequence_limit_point_iff {u : ℕ → X} {x : X} :
    MapClusterPt x atTop u ↔ ∀ N : ℕ, ∀ ε > 0, ∃ n ≥ N, dist (u n) x ≤ ε := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  constructor
  · intro h N ε hε
    obtain ⟨n, hn, hball⟩ := frequently_atTop.1 (h ε hε) N
    exact ⟨n, hn, (show dist (u n) x < ε from hball).le⟩
  · intro h ε hε
    apply frequently_atTop.2
    intro N
    obtain ⟨n, hn, hd⟩ := h N (ε / 2) (half_pos hε)
    exact ⟨n, hn, hd.trans_lt (half_lt_self hε)⟩

/-- 12.4.5 and Exercise 12.4.2. -/
theorem sequence_limit_point_iff_subseq {u : ℕ → X} {x : X} :
    MapClusterPt x atTop u ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  constructor
  · exact TopologicalSpace.FirstCountableTopology.tendsto_subseq
  · rintro ⟨φ, hφ, hlim⟩
    exact hlim.mapClusterPt.of_comp hφ.tendsto_atTop

/-- 12.4.6. -/
theorem cauchy_iff_dist {u : ℕ → X} :
    CauchySeq u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, dist (u j) (u k) < ε :=
  Metric.cauchySeq_iff

/-- 12.4.7 and Exercise 12.4.3. -/
theorem convergent_is_cauchy {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    CauchySeq u :=
  hu.cauchySeq

/-- 12.4.9 and Exercise 12.4.4. -/
theorem cauchy_tendsto_of_subseq {u : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hu : CauchySeq u) (hφ : StrictMono φ) (h : Tendsto (u ∘ φ) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop h

/-- 12.4.10. Metric completeness is sequential completeness. -/
theorem complete_iff_all_cauchy_converge :
    CompleteSpace X ↔ ∀ u : ℕ → X, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x) :=
  ⟨fun h _ hu => letI := h; cauchy_converges hu, Metric.complete_of_cauchySeq_tendsto⟩

/-- 12.4.12(a) and Exercise 12.4.7(a). -/
theorem complete_subtype_closed (s : Set X) [CompleteSpace s] : IsClosed s :=
  (completeSpace_coe_iff_isComplete.1 (inferInstance : CompleteSpace s)).isClosed

/-- 12.4.12(b) and Exercise 12.4.7(b). -/
theorem closed_subtype_complete [CompleteSpace X] (s : Set X) (hs : IsClosed s) :
    CompleteSpace s :=
  hs.completeSpace_coe

/-- Exercise 12.4.8(c–e), using Mathlib's uniform-space completion. -/
theorem completion_is_complete_dense_isometry :
    CompleteSpace (UniformSpace.Completion X) ∧
    Isometry (fun x : X => (x : UniformSpace.Completion X)) ∧
    DenseRange (fun x : X => (x : UniformSpace.Completion X)) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

/-- 12.5.1. Sequential compactness agrees with Mathlib's open-cover compactness. -/
theorem compact_iff_seq_compact (s : Set X) : IsCompact s ↔ IsSeqCompact s :=
  UniformSpace.isCompact_iff_isSeqCompact

/-- 12.5.3. The ambient type is nonempty so even the empty set lies in some ball. -/
theorem bounded_iff_subset_ball [Nonempty X] (s : Set X) :
    Bornology.IsBounded s ↔ ∃ (x : X) (r : ℝ), 0 < r ∧ s ⊆ Metric.ball x r := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨r, hr, hsub⟩ := h.subset_ball_lt 0 x
    exact ⟨x, r, hr, hsub⟩
  · rintro ⟨x, r, _, h⟩
    exact Metric.isBounded_ball.subset h

/-- 12.5.5 and 12.5.6. -/
theorem compact_set_properties {s : Set X} (hs : IsCompact s) :
    IsComplete s ∧ IsClosed s ∧ Bornology.IsBounded s :=
  ⟨hs.isComplete, hs.isClosed, hs.isBounded⟩

/-- 12.5.8 and Exercise 12.5.11, with the converse. -/
theorem compact_iff_finite_subcover (s : Set X) :
    IsCompact s ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      s ⊆ ⋃ i, U i → ∃ F : Finset ι, s ⊆ ⋃ i ∈ F, U i :=
  isCompact_iff_finite_subcover

/-- 12.5.8. The forward implication for arbitrary index types. -/
theorem compact_finite_subcover {ι : Type*} {s : Set X} (hs : IsCompact s)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (h : s ⊆ ⋃ i, U i) :
    ∃ F : Finset ι, s ⊆ ⋃ i ∈ F, U i :=
  hs.elim_finite_subcover U hU h

/-- 12.5.9 and Exercise 12.5.6. -/
theorem nested_compacts_nonempty (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hne : ∀ n, (K n).Nonempty) (hanti : Antitone K) : (⋂ n, K n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => hanti (Nat.le_succ n)) hne (hK 0) (fun n => (hK n).isClosed)

/-- 12.5.10(a). -/
theorem subset_compact_iff_closed {s t : Set X} (hs : IsCompact s) (h : t ⊆ s) :
    IsCompact t ↔ IsClosed t :=
  ⟨IsCompact.isClosed, fun ht => hs.of_isClosed_subset ht h⟩

/-- 12.5.10(b). -/
theorem finite_union_compact {ι : Type*} (I : Finset ι) (K : ι → Set X)
    (hK : ∀ i ∈ I, IsCompact (K i)) : IsCompact (⋃ i ∈ I, K i) :=
  I.finite_toSet.isCompact_biUnion hK

/-- 12.5.10(c). -/
theorem finite_set_compact {s : Set X} (hs : s.Finite) : IsCompact s :=
  hs.isCompact

/-- Exercise 12.5.4. Constant maps need not send open sets to open sets. -/
theorem continuous_image_open_counterexample :
    ∃ (f : ℝ → ℝ) (V : Set ℝ), Continuous f ∧ IsOpen V ∧ ¬ IsOpen (f '' V) := by
  refine ⟨fun _ => 0, univ, continuous_const, isOpen_univ, ?_⟩
  rw [Set.Nonempty.image_const (Set.univ_nonempty : (univ : Set ℝ).Nonempty)]
  exact not_isOpen_singleton (0 : ℝ)

/-- Exercise 12.5.5. The image of the whole real line under exp omits its boundary at zero. -/
theorem continuous_image_closed_counterexample :
    ∃ (f : ℝ → ℝ) (F : Set ℝ), Continuous f ∧ IsClosed F ∧ ¬ IsClosed (f '' F) := by
  refine ⟨Real.exp, univ, Real.continuous_exp, isClosed_univ, ?_⟩
  rw [image_univ, Real.range_exp]
  intro h
  have := h.closure_eq
  rw [closure_Ioi] at this
  have hz : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  rw [this] at hz
  exact (lt_irrefl (0 : ℝ)) (mem_Ioi.mp hz)

/-- Exercise 12.5.9. -/
theorem compact_iff_every_seq_has_limit_point (s : Set X) :
    IsCompact s ↔ ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∃ x ∈ s, MapClusterPt x atTop u := by
  rw [compact_iff_seq_compact]
  constructor
  · intro h u hu
    obtain ⟨x, hx, φ, hφ, hlim⟩ := h hu
    exact ⟨x, hx, sequence_limit_point_iff_subseq.2 ⟨φ, hφ, hlim⟩⟩
  · intro h u hu
    obtain ⟨x, hx, hcluster⟩ := h u hu
    exact ⟨x, hx, sequence_limit_point_iff_subseq.1 hcluster⟩

/-- Exercise 12.5.10(a–c). -/
theorem totally_bounded_compact_criteria (s : Set X) :
    (TotallyBounded s → Bornology.IsBounded s) ∧
    (IsCompact s ↔ TotallyBounded s ∧ IsComplete s) :=
  ⟨TotallyBounded.isBounded, isCompact_iff_totallyBounded_isComplete⟩

/-- Exercise 12.5.13. The rectangular product is compact for the usual product topology. -/
theorem compact_rectangle {s t : Set ℝ} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (s ×ˢ t) :=
  hs.prod ht

/-- Exercise 12.5.14. A nonempty compact set contains a closest point. -/
theorem compact_has_closest_point {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) (x : X) :
    ∃ y ∈ s, dist x y = Metric.infDist x s := by
  obtain ⟨y, hy, heq⟩ := hs.exists_infDist_eq_dist hne x
  exact ⟨y, hy, heq.symm⟩

/-- Exercise 12.5.15. -/
theorem compact_finite_intersection {ι : Type*} [CompactSpace X]
    (K : ι → Set X) (hK : ∀ i, IsClosed (K i))
    (h : ∀ F : Finset ι, (⋂ i ∈ F, K i).Nonempty) : (⋂ i, K i).Nonempty := by
  simpa only [univ_inter] using
    (isCompact_univ.inter_iInter_nonempty K hK fun F => by simpa only [univ_inter] using h F)

/-- Exercise 12.4.5. Every cluster point of a sequence adheres to its range. -/
theorem sequence_limit_point_adherent {u : ℕ → X} {x : X} (h : MapClusterPt x atTop u) :
    x ∈ closure (range u) := by
  obtain ⟨φ, _, hφ⟩ := sequence_limit_point_iff_subseq.1 h
  exact adherent_iff_seq_limit.2 ⟨u ∘ φ, fun n => mem_range_self (φ n), hφ⟩

/-- Exercise 12.4.5. A value visited just once can adhere to the range without being a limit point. -/
theorem range_adherent_not_sequence_limit :
    ∃ u : ℕ → ℝ, (0 : ℝ) ∈ closure (range u) ∧ ¬ MapClusterPt 0 atTop u := by
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else 1
  refine ⟨u, subset_closure ⟨0, rfl⟩, fun h => ?_⟩
  obtain ⟨n, hn, hd⟩ := sequence_limit_point_iff.1 h 1 (1 / 2) (by norm_num)
  have hn0 : n ≠ 0 := by omega
  norm_num [u, hn0, Real.dist_eq] at hd

/-- Exercise 12.4.6. A Cauchy sequence has at most one subsequential limit. -/
theorem cauchy_limit_point_unique {u : ℕ → X} (hu : CauchySeq u) {x y : X}
    (hx : MapClusterPt x atTop u) (hy : MapClusterPt y atTop u) : x = y := by
  obtain ⟨φ, hφ, hlimφ⟩ := sequence_limit_point_iff_subseq.1 hx
  obtain ⟨ψ, hψ, hlimψ⟩ := sequence_limit_point_iff_subseq.1 hy
  exact limit_unique (cauchy_tendsto_of_subseq hu hφ hlimφ) (cauchy_tendsto_of_subseq hu hψ hlimψ)

/-- Exercise 12.5.1. The real metric and interval definitions of boundedness agree. -/
theorem real_bounded_iff_subset_interval (s : Set ℝ) :
    Bornology.IsBounded s ↔ ∃ a b : ℝ, s ⊆ Icc a b := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h.subset_closedBall (0 : ℝ)
    exact ⟨-r, r, by simpa [Real.closedBall_eq_Icc] using hr⟩
  · rintro ⟨a, b, hab⟩
    exact (Metric.isBounded_Icc a b).subset hab

end AnalysisII.Chapter12

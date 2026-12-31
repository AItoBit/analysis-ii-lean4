import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology BigOperators

namespace AnalysisII.Chapter13

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- §13.1. The epsilon-delta condition at every point. -/
theorem continuous_iff_epsilon_delta {f : X → Y} :
    Continuous f ↔ ∀ x ε, 0 < ε → ∃ δ > 0, ∀ y, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuous_iff

/-- §13.2. The product map formed from two continuous maps is continuous. -/
theorem continuous_pair {f : X → Y} {g : X → Z}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x, g x)) :=
  hf.prodMk hg

/-- §13.3. Continuous images of compact sets are compact. -/
theorem compact_image {s : Set X} {f : X → Y} (hs : IsCompact s) (hf : ContinuousOn f s) :
    IsCompact (f '' s) :=
  hs.image_of_continuousOn hf

/-- §13.3. Heine–Cantor on a compact subset of a metric space. -/
theorem uniform_continuity_on_compact {s : Set X} {f : X → Y}
    (hs : IsCompact s) (hf : ContinuousOn f s) :
    UniformContinuousOn f s :=
  hs.uniformContinuousOn_of_continuous hf

/-- §13.4. Continuous images of connected sets are connected. -/
theorem connected_image {s : Set X} {f : X → Y}
    (hs : IsConnected s) (hf : ContinuousOn f s) :
    IsConnected (f '' s) :=
  hs.image f hf

/-- §13.5. Continuity in terms of open inverse images. -/
theorem continuous_iff_open_preimages {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} : Continuous f ↔ ∀ s : Set B, IsOpen s → IsOpen (f ⁻¹' s) :=
  ⟨fun h s hs => h.isOpen_preimage s hs, fun h => ⟨h⟩⟩

/-- §13.1 (Theorem 13.1.4). Sequential criterion at a point. -/
theorem continuousAt_iff_preserves_seq_limit {f : X → Y} {x : X} :
    ContinuousAt f x ↔ ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
      Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
  tendsto_nhds_iff_seq_tendsto

/-- §13.1 (Theorem 13.1.4). Open-neighborhood criterion at a point. -/
theorem continuousAt_iff_open_neighborhoods {f : X → Y} {x : X} :
    ContinuousAt f x ↔ ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ MapsTo f U V := by
  constructor
  · intro h V hV hx
    obtain ⟨U, hU, ho, hm⟩ := mem_nhds_iff.mp (h (hV.mem_nhds hx))
    exact ⟨U, ho, hm, hU⟩
  · intro h
    show Tendsto f (𝓝 x) (𝓝 (f x))
    intro V hV
    obtain ⟨W, hWV, hWopen, hx⟩ := mem_nhds_iff.mp hV
    obtain ⟨U, hU, hxU, hUW⟩ := h W hWopen hx
    change f ⁻¹' V ∈ 𝓝 x
    exact mem_of_superset (hU.mem_nhds hxU) (hUW.mono_right hWV)

/-- §13.1 (Theorem 13.1.5). Continuity is equivalent to sequential continuity. -/
theorem continuous_iff_preserves_seq_limits {f : X → Y} :
    Continuous f ↔ ∀ (x : X) (u : ℕ → X), Tendsto u atTop (𝓝 x) →
      Tendsto (f ∘ u) atTop (𝓝 (f x)) := by
  simp only [continuous_iff_continuousAt, continuousAt_iff_preserves_seq_limit]

/-- §13.1 (Theorem 13.1.5). The dual criterion uses closed inverse images. -/
theorem continuous_iff_closed_preimages {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} : Continuous f ↔ ∀ s : Set B, IsClosed s → IsClosed (f ⁻¹' s) :=
  continuous_iff_isClosed

/-- §13.1 (Corollary 13.1.7). Composition preserves pointwise and global continuity. -/
theorem continuity_composition {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B} {g : B → C} {x : A} :
    (ContinuousAt f x → ContinuousAt g (f x) → ContinuousAt (g ∘ f) x) ∧
    (Continuous f → Continuous g → Continuous (g ∘ f)) :=
  ⟨fun hf hg => hg.comp hf, fun hf hg => hg.comp hf⟩

/-- §13.1 (Example 13.1.8). Squaring preserves continuity. -/
theorem continuous_square {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => f x ^ 2) := hf.pow 2

/-- §13.1 (Exercises 13.1.5 and 13.1.6). Inclusion and domain restriction. -/
theorem continuous_domain_restriction {S : Set X} {f : X → Y} {x : S} :
    Continuous (Subtype.val : S → X) ∧
    (ContinuousAt f (x : X) → ContinuousAt (fun y : S => f y) x) ∧
    (Continuous f → Continuous (fun y : S => f y)) :=
  ⟨continuous_subtype_val, fun h => h.comp continuous_subtype_val.continuousAt,
    fun h => h.comp continuous_subtype_val⟩

/-- §13.1 (Exercise 13.1.7). The subspace topology preserves continuity after
restricting the codomain. -/
theorem continuous_restricted_codomain {S : Set Y} {f : X → Y} (h : ∀ x, f x ∈ S) (x : X) :
    (ContinuousAt f x ↔ ContinuousAt (fun y => (⟨f y, h y⟩ : S)) x) ∧
    (Continuous f ↔ Continuous (fun y => (⟨f y, h y⟩ : S))) := by
  constructor
  · have hj : Topology.IsInducing (Subtype.val : S → Y) := .subtypeVal
    have hh := hj.continuousAt_iff
        (f := fun y : X => (⟨f y, h y⟩ : S)) (x := x)
    exact hh.symm
  · exact ⟨fun hf => hf.subtype_mk h, fun hf => continuous_subtype_val.comp hf⟩

/-- §13.2 (Lemma 13.2.1). Product continuity at a point and on the whole domain. -/
theorem product_continuity_iff {f : X → Y} {g : X → Z} (x : X) :
    (ContinuousAt (fun y => (f y, g y)) x ↔ ContinuousAt f x ∧ ContinuousAt g x) ∧
    (Continuous (fun y => (f y, g y)) ↔ Continuous f ∧ Continuous g) := by
  constructor
  · exact ⟨fun h => ⟨continuous_fst.continuousAt.comp h, continuous_snd.continuousAt.comp h⟩,
      fun h => h.1.prodMk h.2⟩
  · exact ⟨fun h => ⟨continuous_fst.comp h, continuous_snd.comp h⟩, fun h => h.1.prodMk h.2⟩

/-- §13.2 (Lemma 13.2.2 and Corollary 13.2.3). The pointwise limit laws
expressed as continuity at a point. -/
theorem continuousAt_real_operations {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (c : ℝ) :
    ContinuousAt (fun y => f y + g y) x ∧ ContinuousAt (fun y => f y - g y) x ∧
    ContinuousAt (fun y => f y * g y) x ∧ ContinuousAt (fun y => max (f y) (g y)) x ∧
    ContinuousAt (fun y => min (f y) (g y)) x ∧ ContinuousAt (fun y => c * f y) x ∧
    (g x ≠ 0 → ContinuousAt (fun y => f y / g y) x) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, hf.max hg, hf.min hg, continuousAt_const.mul hf,
    fun hn => hf.div hg hn⟩

/-- §13.2 (Lemma 13.2.2 and Corollary 13.2.3). Continuity on the whole domain. -/
theorem continuous_real_operations {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    Continuous (fun y => f y + g y) ∧ Continuous (fun y => f y - g y) ∧
    Continuous (fun y => f y * g y) ∧ Continuous (fun y => max (f y) (g y)) ∧
    Continuous (fun y => min (f y) (g y)) ∧ Continuous (fun y => c * f y) ∧
    ((∀ y, g y ≠ 0) → Continuous (fun y => f y / g y)) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, hf.max hg, hf.min hg, continuous_const.mul hf,
    fun hn => hf.div hg hn⟩

/-- §13.2 (Lemma 13.2.2). Division is continuous on the subset where
the second coordinate is nonzero. -/
theorem continuous_division_on : ContinuousOn (fun p : ℝ × ℝ => p.1 / p.2)
    {p : ℝ × ℝ | p.2 ≠ 0} :=
  continuous_fst.continuousOn.div continuous_snd.continuousOn (fun _ hx => hx)

/-- §13.2 (Exercise 13.2.3). Absolute value preserves continuity. -/
theorem continuous_abs_comp {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => |f x|) := continuous_abs.comp hf

/-- §13.2 (Exercise 13.2.4). Both coordinate projections preserve continuity
when precomposed with a continuous map. -/
theorem continuous_via_projections {f : ℝ → X} (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ => f p.1) ∧ Continuous (fun p : ℝ × ℝ => f p.2) :=
  ⟨hf.comp continuous_fst, hf.comp continuous_snd⟩

/-- §13.2 (Exercise 13.2.5). Bivariate polynomial expressions in continuous functions. -/
theorem continuous_bivariate_polynomial {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (m n : ℕ) (c : ℕ → ℕ → ℝ) :
    Continuous (fun x => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      c i j * f x ^ i * g x ^ j) :=
  continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => (continuous_const.mul (hf.pow i)).mul (hg.pow j)

/-- §13.2 (Exercise 13.2.7). Finite sums of monomials in finitely many
continuous coordinates are continuous. -/
theorem continuous_multivariate_polynomial {ι : Type*} [Fintype ι] {f : ι → X → ℝ}
    (hf : ∀ j, Continuous (f j)) (I : Finset (ι → ℕ)) (c : (ι → ℕ) → ℝ) :
    Continuous (fun x => ∑ i ∈ I, c i * ∏ j, (f j x) ^ i j) :=
  continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_finset_prod _ fun j _ => (hf j).pow (i j))

/-- §13.2 (Exercise 13.2.10). Joint continuity implies separate continuity. -/
theorem continuous_sections {f : Y × Z → X} (hf : Continuous f) (y : Y) (z : Z) :
    Continuous (fun z' => f (y, z')) ∧ Continuous (fun y' => f (y', z)) :=
  ⟨hf.comp (continuous_const.prodMk continuous_id), hf.comp (continuous_id.prodMk continuous_const)⟩

/-- §13.3 (Proposition 13.3.2 and Exercise 13.5.17). Boundedness and
attainment of extrema on a nonempty compact set. -/
theorem compact_real_extrema {A : Type*} [TopologicalSpace A] {s : Set A} {f : A → ℝ}
    (hs : IsCompact s) (hne : s.Nonempty) (hf : ContinuousOn f s) :
    BddBelow (f '' s) ∧ BddAbove (f '' s) ∧
    (∃ x ∈ s, IsMinOn f s x) ∧ (∃ x ∈ s, IsMaxOn f s x) :=
  ⟨(hs.image_of_continuousOn hf).bddBelow, (hs.image_of_continuousOn hf).bddAbove,
    hs.exists_isMinOn hne hf, hs.exists_isMaxOn hne hf⟩

/-- §13.3 (Definition 13.3.4). The metric criterion for uniform continuity. -/
theorem uniform_continuity_iff_epsilon_delta {f : X → Y} :
    UniformContinuous f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ {x y : X}, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuous_iff

/-- §13.3 (Theorem 13.3.5). Heine–Cantor and its converse. -/
theorem continuous_iff_uniform_on_compact_space [CompactSpace X] {f : X → Y} :
    Continuous f ↔ UniformContinuous f :=
  ⟨CompactSpace.uniformContinuous_of_continuous, UniformContinuous.continuous⟩

/-- §13.3 (Exercises 13.3.4 and 13.3.5). Uniform continuity of compositions and pairs. -/
theorem uniform_continuity_comp_and_pair {f : X → Y} {g : Y → Z} {k : X → Z}
    (hf : UniformContinuous f) :
    (UniformContinuous g → UniformContinuous (g ∘ f)) ∧
    (UniformContinuous k → UniformContinuous (fun x => (f x, k x))) :=
  ⟨fun hg => hg.comp hf, fun hk => hf.prodMk hk⟩

/-- §13.3 (Exercise 13.3.6). Uniform continuity is preserved by addition and subtraction. -/
theorem uniform_continuity_add_sub {f g : X → ℝ} (hf : UniformContinuous f)
    (hg : UniformContinuous g) :
    UniformContinuous (fun x => f x + g x) ∧ UniformContinuous (fun x => f x - g x) :=
  ⟨hf.add hg, hf.sub hg⟩

/-- §13.4 (Theorem 13.4.5). Connected sets of reals are exactly nonempty order intervals. -/
theorem real_connected_iff_interval {s : Set ℝ} :
    IsConnected s ↔ s.Nonempty ∧ Set.OrdConnected s := by
  exact and_congr_right (fun _ => isPreconnected_iff_ordConnected)

/-- §13.4 (Corollary 13.4.7). Intermediate values, in either endpoint order. -/
theorem connected_intermediate_value {s : Set X} {f : X → ℝ} {a b : X} {y : ℝ}
    (hs : IsConnected s) (hf : ContinuousOn f s) (ha : a ∈ s) (hb : b ∈ s)
    (hy : y ∈ uIcc (f a) (f b)) : ∃ c ∈ s, f c = y := by
  rcases le_total (f a) (f b) with hab | hba
  · rw [uIcc_of_le hab] at hy
    exact hs.isPreconnected.intermediate_value ha hb hf hy
  · rw [uIcc_comm, uIcc_of_le hba] at hy
    exact hs.isPreconnected.intermediate_value hb ha hf hy

/-- §13.4 (Exercise 13.4.6). A nonempty family of connected sets with a common
point has connected union. -/
theorem connected_common_point_union {ι : Type*} [Nonempty ι] {s : ι → Set X}
    (hne : (⋂ i, s i).Nonempty) (hs : ∀ i, IsConnected (s i)) :
    IsConnected (⋃ i, s i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, mem_iUnion_of_mem i (mem_iInter.mp hx i)⟩,
    isPreconnected_iUnion ⟨x, hx⟩ (fun j => (hs j).isPreconnected)⟩

/-- §13.4 (Exercises 13.4.7 and 13.4.8). Path connectedness and closure. -/
theorem connected_path_and_closure {s : Set X} :
    (IsPathConnected s → IsConnected s) ∧ (IsConnected s → IsConnected (closure s)) :=
  ⟨IsPathConnected.isConnected, IsConnected.closure⟩

/-- §13.4 (Exercise 13.4.9). The relation defined by a common connected set
agrees with equality of connected components. -/
theorem common_connected_set_iff_component_eq {x y : X} :
    (∃ s : Set X, IsConnected s ∧ x ∈ s ∧ y ∈ s) ↔
    connectedComponent x = connectedComponent y := by
  constructor
  · rintro ⟨s, hs, hx, hy⟩
    exact connectedComponent_eq (hs.isPreconnected.subset_connectedComponent hx hy)
  · intro h
    exact ⟨connectedComponent x, isConnected_connectedComponent, mem_connectedComponent,
      h.symm ▸ mem_connectedComponent⟩

/-- §13.4 (Exercise 13.4.9). Connected components are closed and connected. -/
theorem connected_component_properties (x : X) :
    IsClosed (connectedComponent x) ∧ IsConnected (connectedComponent x) :=
  ⟨isClosed_connectedComponent, isConnected_connectedComponent⟩

/-- §13.4 (Exercise 13.4.10). A continuous real function on a compact connected
set has a closed interval as its image. -/
theorem compact_connected_real_image {s : Set X} {f : X → ℝ}
    (hc : IsCompact s) (hs : IsConnected s) (hf : ContinuousOn f s) :
    ∃ a b : X, a ∈ s ∧ b ∈ s ∧ f '' s = Icc (f a) (f b) := by
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hs.nonempty hf
  obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hs.nonempty hf
  refine ⟨a, b, ha, hb, ?_⟩
  refine Subset.antisymm ?_ (hs.isPreconnected.intermediate_value ha hb hf)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hmin hx, hmax hx⟩

/-- §13.5 (Exercises 13.5.2 and 13.5.15). Metric and topological convergence
agree, as do the metric and topological definitions of continuity at a point. -/
theorem metric_topology_equivalences {u : ℕ → X} {x : X} {f : X → Y} :
    (Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (u n) x < ε) ∧
    (ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0, ∀ z, dist z x < δ → dist (f z) (f x) < ε) :=
  ⟨Metric.tendsto_atTop, Metric.continuousAt_iff⟩

/-- §13.5 (Exercises 13.5.4 and 13.5.16). Metric spaces are Hausdorff,
Hausdorff limits are unique, and topological continuity preserves sequence limits. -/
theorem continuity_and_Hausdorff_limits {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space B] {f : A → B} {u : ℕ → A} {a : A} {b c : B}
    (hf : ContinuousAt f a) (hu : Tendsto u atTop (𝓝 a)) :
    T2Space X ∧ Tendsto (f ∘ u) atTop (𝓝 (f a)) ∧
    (Tendsto (f ∘ u) atTop (𝓝 b) → Tendsto (f ∘ u) atTop (𝓝 c) → b = c) :=
  ⟨inferInstance, hf.tendsto.comp hu, tendsto_nhds_unique⟩

/-- §13.5 (Exercises 13.5.10 and 13.5.14). Sequence limits are adherent points,
and closed subsets of compact sets are compact. -/
theorem topology_closure_and_compact {A : Type*} [TopologicalSpace A]
    {u : ℕ → A} {s t : Set A} {x : A} (hu : ∀ n, u n ∈ s)
    (hx : Tendsto u atTop (𝓝 x)) (hs : IsCompact s) (ht : IsClosed t) (hts : t ⊆ s) :
    x ∈ closure s ∧ IsCompact t :=
  ⟨isClosed_closure.mem_of_tendsto hx (Eventually.of_forall fun n => subset_closure (hu n)),
    hs.of_isClosed_subset ht hts⟩

private noncomputable def jumpAtZero (x : ℝ) : ℝ := if x = 0 then 1 else 0

private theorem jumpAtZero_not_continuousAt : ¬ ContinuousAt jumpAtZero 0 := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
  have hh := hball (x := δ / 2)
  have hy : dist (δ / 2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  specialize hh hy
  norm_num [jumpAtZero, (half_pos hδ).ne', Real.dist_eq] at hh

/-- §13.1 (Exercise 13.1.4). A continuous composite can have either or both factors discontinuous. -/
theorem continuous_composition_counterexamples :
    (∃ f g : ℝ → ℝ, ¬ Continuous f ∧ Continuous g ∧ Continuous (g ∘ f)) ∧
    (∃ f g : ℝ → ℝ, Continuous f ∧ ¬ Continuous g ∧ Continuous (g ∘ f)) ∧
    (∃ f g : ℝ → ℝ, ¬ Continuous f ∧ ¬ Continuous g ∧ Continuous (g ∘ f)) := by
  have h : ¬ Continuous jumpAtZero := fun h => jumpAtZero_not_continuousAt h.continuousAt
  refine ⟨⟨jumpAtZero, fun _ => 0, h, continuous_const, continuous_const⟩,
    ⟨fun _ => 0, jumpAtZero, continuous_const, h, continuous_const⟩, ?_⟩
  let f : ℝ → ℝ := fun x => jumpAtZero x + 1
  have hf : ¬ Continuous f := by
    intro hf
    apply h
    convert hf.sub (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))) using 1
    ext x
    simp [f]
  refine ⟨f, jumpAtZero, hf, h, ?_⟩
  have heq : jumpAtZero ∘ f = fun _ => 0 := by
    funext x
    have hfx : 0 < f x := by
      unfold f jumpAtZero
      split <;> norm_num
    simp [Function.comp_def, jumpAtZero, hfx.ne']
  rw [heq]
  exact continuous_const

/-- §13.1 (Exercise 13.1.6). Restricting to a singleton can hide discontinuity at its point. -/
theorem domain_restriction_counterexample :
    ∃ (f : ℝ → ℝ) (s : Set ℝ) (x : s),
      ¬ ContinuousAt f (x : ℝ) ∧ ContinuousAt (fun y : s => f y) x := by
  refine ⟨jumpAtZero, {0}, ⟨0, by simp⟩, jumpAtZero_not_continuousAt, ?_⟩
  have heq : (fun y : ({0} : Set ℝ) => jumpAtZero (y : ℝ)) = fun _ => 1 := by
    funext y
    have hy : (y : ℝ) = 0 := mem_singleton_iff.mp y.property
    simp [jumpAtZero, hy]
  rw [heq]
  exact continuousAt_const

private noncomputable def separateExample (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

/-- §13.2 (Exercise 13.2.11). Separate continuity can hold without joint continuity. -/
theorem separately_continuous_not_joint :
    ∃ f : ℝ × ℝ → ℝ,
      (∀ x : ℝ, Continuous (fun y : ℝ => f (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => f (x, y))) ∧ ¬ Continuous f := by
  refine ⟨separateExample, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx, separateExample, continuous_const]
    · exact (continuous_const.mul continuous_id).div
        ((continuous_const (y := x ^ 2)).add (continuous_id.pow 2)) (fun y => by positivity)
  · intro y
    by_cases hy : y = 0
    · simp [hy, separateExample, continuous_const]
    · exact (continuous_id.mul continuous_const).div
        ((continuous_id.pow 2).add (continuous_const (y := y ^ 2))) (fun x => by positivity)
  · intro h
    have hdiag : ContinuousAt (fun x : ℝ => separateExample (x, x)) (0 : ℝ) :=
      (h.comp (continuous_id.prodMk continuous_id)).continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hdiag (1/4) (by norm_num)
    have hd : dist (δ / 2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    have hvalue : separateExample (δ / 2, δ / 2) = 1 / 2 := by
      unfold separateExample
      dsimp
      field_simp [show (δ / 2) ^ 2 + (δ / 2) ^ 2 ≠ 0 by positivity]
      ring
    have hh := hball hd
    change dist (separateExample (δ / 2, δ / 2)) (separateExample (0, 0)) < 1 / 4 at hh
    rw [hvalue] at hh
    norm_num [separateExample, Real.dist_eq] at hh

/-- §13.4 (Exercises 13.4.1 and 13.4.2). Connected subsets of discrete spaces
are singletons, and continuous maps from connected domains to discrete spaces are constant. -/
theorem discrete_connected_and_continuous {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] [PreconnectedSpace A] {s : Set B} {f : A → B} :
    (IsConnected s → s.Subsingleton) ∧ (Continuous f ↔ ∀ x y, f x = f y) := by
  exact ⟨fun hs => hs.isPreconnected.subsingleton,
    ⟨fun hf x y => (isPreconnected_univ.image f hf.continuousOn).subsingleton
      ⟨x, trivial, rfl⟩ ⟨y, trivial, rfl⟩, continuous_of_const⟩⟩

/-- §13.4 (Exercise 13.4.8). Removing an interior point of an interval can
disconnect it without changing its closure. -/
theorem connected_closure_counterexample :
    ∃ s : Set ℝ, IsConnected (closure s) ∧ ¬ IsConnected s := by
  let s : Set ℝ := Iio 0 ∪ Ioi 0
  have hh : closure s = univ := by
    rw [show s = Iio 0 ∪ Ioi 0 by rfl, closure_union, closure_Iio, closure_Ioi]
    ext x
    simp [le_total x (0 : ℝ)]
  refine ⟨s, hh ▸ isConnected_univ, fun hs => ?_⟩
  have hs' := real_connected_iff_interval.mp hs
  have hl : (-1 : ℝ) ∈ s := Or.inl (by norm_num)
  have hr : (1 : ℝ) ∈ s := Or.inr (by norm_num)
  have hz : (0 : ℝ) ∈ s := by
    haveI : Set.OrdConnected s := hs'.2
    exact (ordConnected_iff.mp hs'.2) (-1) hl 1 hr (by norm_num) ⟨by norm_num, by norm_num⟩
  simp [s] at hz

/-- §13.5 (Exercise 13.5.6, corrected). Distinct points of an infinite
cofinite space cannot be separated by disjoint open neighborhoods. -/
theorem infinite_cofinite_not_Hausdorff {A : Type*} [Infinite A] : ¬ T2Space (CofiniteTopology A) := by
  intro h
  letI : Infinite (CofiniteTopology A) := Infinite.of_injective CofiniteTopology.of CofiniteTopology.of.injective
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (CofiniteTopology A)
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hxy
  have hfinite : (U ∩ V)ᶜ.Finite := by
    rw [compl_inter]
    exact ((CofiniteTopology.isOpen_iff.mp hU) ⟨x, hx⟩).union
      ((CofiniteTopology.isOpen_iff.mp hV) ⟨y, hy⟩)
  rw [disjoint_iff_inter_eq_empty.mp hd, compl_empty] at hfinite
  exact Set.infinite_univ hfinite

/-- Exercise 13.2.6. A finite-dimensional Euclidean-valued map is continuous exactly
when its coordinate functions are continuous. -/
theorem continuous_euclidean_iff_coordinates {ι : Type*} [Fintype ι]
    {f : X → EuclideanSpace ℝ ι} : Continuous f ↔ ∀ i, Continuous (fun x => f x i) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph
  constructor
  · intro h
    exact continuous_pi_iff.1 (e.continuous.comp h)
  · intro h
    have hc : Continuous (fun x => e (f x)) := continuous_pi h
    simpa only [Function.comp_def, e.symm_apply_apply] using e.symm.continuous.comp hc

/-- Exercise 13.3.3. Squaring on the real line is continuous but fails the uniform condition. -/
theorem real_square_not_uniformContinuous : ¬ UniformContinuous (fun x : ℝ => x ^ 2) := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuous_iff.mp h 1 zero_lt_one
  have hd : 0 < δ / 2 := half_pos hδ
  let x : ℝ := δ⁻¹
  let y : ℝ := x + δ / 2
  have hxy : dist x y < δ := by
    rw [Real.dist_eq]
    change |x - (x + δ / 2)| < δ
    rw [show x - (x + δ / 2) = -(δ / 2) by ring, abs_neg, abs_of_pos hd]
    exact half_lt_self hδ
  have hprod : x * (δ / 2) = 1 / 2 := by dsimp [x]; field_simp [hδ.ne']
  have hh := hbound hxy
  rw [Real.dist_eq] at hh
  have hn := (neg_abs_le (x ^ 2 - y ^ 2)).trans_lt' (by linarith : -1 < -|x ^ 2 - y ^ 2|)
  have hnon := sq_nonneg (δ / 2)
  dsimp [y] at hn
  nlinarith only [hn, hprod, hnon]

/-- Exercise 13.3.6. Multiplication on the real plane is not uniformly continuous. -/
theorem real_mul_not_uniformContinuous :
    ¬ UniformContinuous (fun p : ℝ × ℝ => p.1 * p.2) := by
  intro h
  have hdiag : UniformContinuous (fun x : ℝ => (x, x)) := uniformContinuous_id.prodMk uniformContinuous_id
  exact real_square_not_uniformContinuous (by simpa [Function.comp_def, pow_two] using h.comp hdiag)

/-- Exercise 13.3.6. Scalar multiples and absolute values preserve uniform continuity. -/
theorem uniform_continuity_abs_and_scale {f : X → ℝ} (hf : UniformContinuous f) (c : ℝ) :
    UniformContinuous (fun x => |f x|) ∧ UniformContinuous (fun x => c * f x) :=
  ⟨Real.uniformContinuous_abs.comp hf, hf.const_smul c⟩

/-- Exercise 13.3.6. The maximum and minimum of two uniformly continuous functions
are uniformly continuous. -/
theorem uniform_continuity_max_min {f g : X → ℝ} (hf : UniformContinuous f)
    (hg : UniformContinuous g) :
    UniformContinuous (fun x => max (f x) (g x)) ∧ UniformContinuous (fun x => min (f x) (g x)) := by
  have hab := Real.uniformContinuous_abs.comp (hf.sub hg)
  have hemax (a b : ℝ) : max a b = (1 / 2 : ℝ) * (a + b + |a - b|) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hemin (a b : ℝ) : min a b = (1 / 2 : ℝ) * (a + b - |a - b|) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  exact ⟨by simpa only [hemax] using ((hf.add hg).add hab).const_smul (1 / 2 : ℝ),
    by simpa only [hemin] using ((hf.add hg).sub hab).const_smul (1 / 2 : ℝ)⟩

/-- 13.4.1. In a connected space the only clopen sets are empty and universal. -/
theorem connected_clopen_trivial {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (s : Set A) : IsClopen s ↔ s = ∅ ∨ s = univ :=
  isClopen_iff

/-- 13.4.1 and 13.4.3. A relative separation by two open sets is trivial on a
preconnected subset. -/
theorem preconnected_iff_no_relative_separation {A : Type*} [TopologicalSpace A] (s : Set A) :
    IsPreconnected s ↔
      ∀ u v, IsOpen u → IsOpen v → s ⊆ u ∪ v → s ∩ (u ∩ v) = ∅ → s ⊆ u ∨ s ⊆ v :=
  isPreconnected_iff_subset_of_disjoint


/-- Exercise 13.2.8. The sum metric on a product induces the product topology. -/
theorem sum_metric_product :
    (∀ a b : WithLp 1 (X × Y), dist a b = dist a.fst b.fst + dist a.snd b.snd) ∧
      Continuous (WithLp.equiv 1 (X × Y)) ∧ Continuous (WithLp.equiv 1 (X × Y)).symm := by
  refine ⟨fun a b => ?_, WithLp.prod_continuous_equiv _ _ _, WithLp.prod_continuous_equiv_symm _ _ _⟩
  simpa using WithLp.prod_dist_eq_add (p := 1) (by simp) a b

/-- Exercise 13.3.6. Even positive nonvanishing denominators do not in
general preserve uniform continuity under division. -/
theorem reciprocal_not_uniform_on_positive_reals :
    ¬ UniformContinuousOn (fun x : ℝ => 1 / x) (Ioi 0) := by
  intro h
  obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuousOn_iff.mp h 1 zero_lt_one
  let x := min (δ / 2) (1 / 4 : ℝ)
  have hx : 0 < x := lt_min (half_pos hδ) (by norm_num)
  have hsmall : x ≤ 1 / 4 := min_le_right _ _
  have hxδ : x < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hdist : dist (2 * x) x < δ := by
    rwa [Real.dist_eq, show 2 * x - x = x by ring, abs_of_pos hx]
  have hi := hbound (2 * x) (by exact mul_pos (by norm_num) hx) x hx hdist
  rw [dist_comm, Real.dist_eq, show 1 / x - 1 / (2 * x) = 1 / (2 * x) by
    field_simp [hx.ne']; ring, abs_of_pos (by positivity)] at hi
  have hh := (div_lt_iff₀ (show 0 < 2 * x by positivity)).mp hi
  linarith


private theorem iterated_extrema_of_product_limit {A B : Type*} {l : Filter A}
    {m : Filter B} [m.NeBot] {f : A × B → EReal} {v : EReal}
    (h : Tendsto f (l ×ˢ m) (𝓝 v)) :
    Tendsto (fun x => limsup (fun y => f (x, y)) m) l (𝓝 v) ∧
      Tendsto (fun x => liminf (fun y => f (x, y)) m) l (𝓝 v) := by
  have lower {c : EReal} (hc : c < v) :
      ∀ᶠ x in l, c < liminf (fun y => f (x, y)) m := by
    obtain ⟨d, hcd, hdv⟩ := exists_between hc
    obtain ⟨U, hU, V, hV, hsub⟩ := mem_prod_iff.mp (h (Ioi_mem_nhds hdv))
    filter_upwards [hU] with x hx
    refine hcd.trans_le (le_liminf_of_le (h := ?_))
    filter_upwards [hV] with y hy
    exact (show d < f (x, y) from hsub ⟨hx, hy⟩).le
  have upper {c : EReal} (hc : v < c) :
      ∀ᶠ x in l, limsup (fun y => f (x, y)) m < c := by
    obtain ⟨d, hvd, hdc⟩ := exists_between hc
    obtain ⟨U, hU, V, hV, hsub⟩ := mem_prod_iff.mp (h (Iio_mem_nhds hvd))
    filter_upwards [hU] with x hx
    refine (limsup_le_of_le (h := ?_)).trans_lt hdc
    filter_upwards [hV] with y hy
    exact (show f (x, y) < d from hsub ⟨hx, hy⟩).le
  exact ⟨tendsto_order.mpr ⟨fun _ hc => (lower hc).mono fun _ hz =>
      hz.trans_le (liminf_le_limsup), fun _ => upper⟩,
    tendsto_order.mpr ⟨fun _ => lower, fun _ hc => (upper hc).mono fun _ hz =>
      (liminf_le_limsup).trans_lt hz⟩⟩

/-- Exercise 13.2.9. For a real function continuous at a point of the plane,
both orders of iterated limsup and liminf converge to the joint value.
The extended reals also encode divergent sections away from the point. -/
theorem continuousAt_iterated_limsup_liminf {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousAt f (a, b)) :
    let v : EReal := f (a, b)
    Tendsto (fun x => limsup (fun y => (f (x, y) : EReal)) (𝓝 b)) (𝓝 a) (𝓝 v) ∧
    Tendsto (fun y => limsup (fun x => (f (x, y) : EReal)) (𝓝 a)) (𝓝 b) (𝓝 v) ∧
    Tendsto (fun x => liminf (fun y => (f (x, y) : EReal)) (𝓝 b)) (𝓝 a) (𝓝 v) ∧
    Tendsto (fun y => liminf (fun x => (f (x, y) : EReal)) (𝓝 a)) (𝓝 b) (𝓝 v) := by
  have h₁ : ContinuousAt (fun p => (f p : EReal)) (a, b) :=
    continuous_coe_real_ereal.continuousAt.comp hf
  have h₂ : ContinuousAt (fun p : ℝ × ℝ => (f (p.2, p.1) : EReal)) (b, a) :=
    h₁.tendsto.comp (g := fun p : ℝ × ℝ => (f p : EReal))
      (f := Prod.swap) (continuous_swap.tendsto (b, a))
  have ha : Tendsto (fun p : ℝ × ℝ => (f p : EReal)) (𝓝 a ×ˢ 𝓝 b) (𝓝 (f (a, b) : EReal)) := by
    rw [← nhds_prod_eq]
    exact h₁.tendsto
  have hb : Tendsto (fun p : ℝ × ℝ => (f (p.2, p.1) : EReal))
      (𝓝 b ×ˢ 𝓝 a) (𝓝 (f (a, b) : EReal)) := by
    rw [← nhds_prod_eq]
    exact h₂.tendsto
  have q₁ := iterated_extrema_of_product_limit ha
  have q₂ := iterated_extrema_of_product_limit hb
  exact ⟨q₁.1, q₂.1, q₁.2, q₂.2⟩

end AnalysisII.Chapter13

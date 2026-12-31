import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import AnalysisII.Chapter12.Models
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Real.Pi.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Filter Set
open scoped ENNReal Topology

namespace AnalysisII.Chapter12

/-- 12.1.13. Shortest-walk length on a connected undirected graph satisfies the metric laws. -/
theorem graph_shortest_walk_metric {V : Type*} (G : SimpleGraph V) (hG : G.Connected) :
    (∀ x, G.dist x x = 0) ∧ (∀ x y, G.dist x y = 0 ↔ x = y) ∧
    (∀ x y, G.dist x y = G.dist y x) ∧
    (∀ x y z, G.dist x z ≤ G.dist x y + G.dist y z) :=
  ⟨fun _ => G.dist_self, fun _ _ => hG.dist_eq_zero_iff, fun _ _ => G.dist_comm,
    fun _ _ _ => hG.dist_triangle⟩

/-- 12.1.16. Deleting a fixed finite prefix preserves and reflects convergence. -/
theorem tendsto_delete_prefix {X : Type*} [TopologicalSpace X] (u : ℕ → X) (x : X) (k : ℕ) :
    Tendsto (fun n => u (n + k)) atTop (𝓝 x) ↔ Tendsto u atTop (𝓝 x) :=
  tendsto_add_atTop_iff_nat k

/-- 12.1.17. The diagonal reciprocal sequence converges for each of the finite ℓp metrics. -/
theorem reciprocal_diagonal_converges (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto (fun n : ℕ => (WithLp.equiv p (Fin 2 → ℝ)).symm (fun _ => ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (0 : PiLp p (fun _ : Fin 2 => ℝ))) := by
  refine (finite_lp_tendsto_iff_coordinatewise p).2 fun i => ?_
  have h : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, PiLp.zero_apply] using tendsto_inv_atTop_zero.comp h

/-- 12.1.17. In the discrete metric the same diagonal sequence does not converge to zero. -/
theorem reciprocal_diagonal_discrete_not_convergent :
    ¬ Tendsto (fun n : ℕ => (fun _ : Fin 2 => ((n : ℝ) + 1)⁻¹ : DiscreteMetric (Fin 2 → ℝ)))
      atTop (@nhds (DiscreteMetric (Fin 2 → ℝ)) _ (fun _ => 0)) := by
  intro h
  obtain ⟨N, hN⟩ := discrete_tendsto_iff.1 h
  have he : (((N : ℝ) + 1)⁻¹) = 0 :=
    congrArg (fun v : DiscreteMetric (Fin 2 → ℝ) => (show Fin 2 → ℝ from v) 0) (hN N le_rfl)
  exact (inv_ne_zero (show (N : ℝ) + 1 ≠ 0 by positivity)) he

/-- 12.2.2. A discrete ball of radius one is a singleton. -/
theorem discrete_ball_one {X : Type*} (x : DiscreteMetric X) :
    Metric.ball x 1 = {x} := by
  classical
  ext y
  by_cases h : y = x <;> simp [Metric.mem_ball, discrete_dist, discreteDistance, h]

/-- 12.2.2. Any radius larger than one gives the whole discrete space. -/
theorem discrete_ball_gt_one {X : Type*} (x : DiscreteMetric X) {r : ℝ} (hr : 1 < r) :
    Metric.ball x r = univ := by
  classical
  refine eq_univ_of_forall fun y => ?_
  by_cases h : y = x
  · simpa [Metric.mem_ball, h] using zero_lt_one.trans hr
  · simpa [Metric.mem_ball, discrete_dist, discreteDistance, h] using hr

/-- 12.2.7. Interior, exterior and boundary of the half-open interval in the example. -/
theorem half_open_interval_parts :
    interior (Ico (1 : ℝ) 2) = Ioo 1 2 ∧
    interior (Ico (1 : ℝ) 2)ᶜ = Iio 1 ∪ Ioi 2 ∧
    frontier (Ico (1 : ℝ) 2) = {1, 2} := by
  refine ⟨interior_Ico, ?_, frontier_Ico (by norm_num)⟩
  rw [interior_compl, closure_Ico (by norm_num)]
  ext x
  simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]

/-- 12.2.8 and Exercise 12.2.1. Every discrete set is its own interior and has empty boundary. -/
theorem discrete_set_parts {X : Type*} (s : Set (DiscreteMetric X)) :
    interior s = s ∧ interior sᶜ = sᶜ ∧ frontier s = ∅ := by
  have h := discrete_clopen s
  refine ⟨h.1.interior_eq, h.2.isOpen_compl.interior_eq, ?_⟩
  rw [← closure_diff_interior, h.2.closure_eq, h.1.interior_eq, diff_self]

/-- 12.3.2. The ambient half-open interval is nonclosed, but its restriction is closed. -/
theorem half_open_interval_relative_closed :
    ¬ IsClosed (Ico (0 : ℝ) 1) ∧
    IsClosed ((Subtype.val ⁻¹' Ico (0 : ℝ) 1) : Set (Ioo (-1 : ℝ) 1)) := by
  constructor
  · intro h
    have hc : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico (by norm_num)]
      exact ⟨zero_le_one, le_rfl⟩
    exact (lt_irrefl (1 : ℝ)) ((h.closure_eq ▸ hc : (1 : ℝ) ∈ Ico 0 1).2)
  · have he : (Subtype.val ⁻¹' Ico (0 : ℝ) 1 : Set (Ioo (-1 : ℝ) 1)) =
        Subtype.val ⁻¹' Ici 0 := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.property.2⟩⟩
    rw [he]
    exact isClosed_Ici.preimage continuous_subtype_val

/-- 12.4.8 and 12.4.11. An irrational real is the limit of a rational Cauchy sequence
that has no rational limit. -/
theorem irrational_rational_cauchy {x : ℝ} (hx : Irrational x) :
    ∃ u : ℕ → ℚ, CauchySeq u ∧ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) ∧
      ¬ ∃ q : ℚ, Tendsto u atTop (𝓝 q) := by
  classical
  have hcast : Isometry ((↑) : ℚ → ℝ) := Isometry.of_dist_eq fun a b => by
    simp [dist_eq_norm, ← Rat.cast_sub]
  obtain ⟨v, hv, hl⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast x)
  choose u hu using hv
  have hl' : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 x) := by simpa only [hu] using hl
  refine ⟨u, ?_, hl', ?_⟩
  · refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl'.cauchySeq ε hε
    exact ⟨N, fun i hi j hj => by simpa only [hcast.dist_eq] using hN i hi j hj⟩
  · rintro ⟨q, hq⟩
    have he := tendsto_nhds_unique (hcast.continuous.tendsto q |>.comp hq) hl'
    exact hx ⟨q, he⟩

/-- 12.4.8. In particular, rational approximants to π have no rational limit. -/
theorem pi_rational_cauchy :
    ∃ u : ℕ → ℚ, CauchySeq u ∧ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 Real.pi) ∧
      ¬ ∃ q : ℚ, Tendsto u atTop (𝓝 q) :=
  irrational_rational_cauchy irrational_pi

/-- Exercise 12.5.13. The rectangular product in the actual Euclidean metric on ℝ². -/
theorem compact_euclidean_rectangle {s t : Set ℝ} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ s ∧ v 1 ∈ t} := by
  let v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2]
  have hv : Continuous v := by
    refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have he : v '' (s ×ˢ t) = {r : EuclideanSpace ℝ (Fin 2) | r 0 ∈ s ∧ r 1 ∈ t} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hx
      refine ⟨(x 0, x 1), hx, ?_⟩
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext i
      fin_cases i <;> rfl
  rw [← he]
  exact (hs.prod ht).image hv

/-- Exercise 12.5.10. Finite ball covers characterize total boundedness. -/
theorem totally_bounded_iff_finite_ball_cover {X : Type*} [MetricSpace X] (s : Set X) :
    TotallyBounded s ↔ ∀ ε > 0, ∃ t : Finset X, s ⊆ ⋃ x ∈ t, Metric.ball x ε := by
  classical
  rw [Metric.totallyBounded_iff]
  constructor
  · intro h ε hε
    obtain ⟨t, hfin, ht⟩ := h ε hε
    exact ⟨hfin.toFinset, by simpa only [Finite.mem_toFinset] using ht⟩
  · intro h ε hε
    obtain ⟨t, ht⟩ := h ε hε
    exact ⟨t, t.finite_toSet, ht⟩


/-- Example 12.4.8. Truncation to n decimal places as an exact rational. -/
noncomputable def decimalTruncation (x : ℝ) (n : ℕ) : ℚ :=
  (⌊x * (10 : ℝ) ^ n⌋ : ℚ) / 10 ^ n

/-- The actual decimal truncations tend to the original real. -/
theorem decimal_truncation_tendsto (x : ℝ) :
    Tendsto (fun n => (decimalTruncation x n : ℝ)) atTop (𝓝 x) := by
  have herror (n : ℕ) :
      0 ≤ x - (decimalTruncation x n : ℝ) ∧
      x - (decimalTruncation x n : ℝ) ≤ 1 / (10 : ℝ) ^ n := by
    let a : ℝ := (10 : ℝ) ^ n
    have ha : 0 < a := by dsimp [a]; positivity
    have h₀ := Int.floor_le (x * a)
    have h₁ := Int.lt_floor_add_one (x * a)
    have hcast : (decimalTruncation x n : ℝ) = (⌊x * a⌋ : ℝ) / a := by
      unfold decimalTruncation a
      push_cast
      rfl
    rw [hcast]
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ ha).mpr h₀), ?_⟩
    rw [le_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    linarith
  have htop : Tendsto (fun n : ℕ => (10 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hzero : Tendsto (fun n : ℕ => 1 / (10 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp htop
  have ht := squeeze_zero (fun n => (herror n).1) (fun n => (herror n).2) hzero
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := x)).sub ht

/-- Example 12.4.8. The displayed decimal sequence for π is Cauchy in ℚ,
and has no limit in ℚ. -/
theorem pi_decimal_truncation_cauchy_no_rational_limit :
    CauchySeq (decimalTruncation Real.pi) ∧
      ¬ ∃ q : ℚ, Tendsto (decimalTruncation Real.pi) atTop (𝓝 q) := by
  have hcast : Isometry ((↑) : ℚ → ℝ) := Isometry.of_dist_eq fun a b => by
    simp [dist_eq_norm, ← Rat.cast_sub]
  have ht := decimal_truncation_tendsto Real.pi
  refine ⟨?_, ?_⟩
  · refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ht.cauchySeq ε hε
    exact ⟨N, fun i hi j hj => by simpa only [hcast.dist_eq] using hN i hi j hj⟩
  · rintro ⟨q, hq⟩
    exact irrational_pi ⟨q, tendsto_nhds_unique ((hcast.continuous.tendsto q).comp hq) ht⟩


/-- Example 12.3.1. The horizontal segment is open in the horizontal axis
with its inherited Euclidean metric, while it fails to be open in the plane. -/
theorem horizontal_segment_relative_open :
    let axis := {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0}
    let segment := {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Ioo (-1 : ℝ) 1 ∧ v 1 = 0}
    IsOpen ((Subtype.val : axis → EuclideanSpace ℝ (Fin 2)) ⁻¹' segment) ∧ ¬ IsOpen segment := by
  dsimp only
  constructor
  · have hc : Continuous (fun v : {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0} =>
        v.val 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
    convert isOpen_Ioo.preimage (f := fun v : {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0} =>
      v.val 0) hc using 1
    ext v
    exact ⟨And.left, fun h => ⟨h, v.property⟩⟩
  · intro h
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h (0 : EuclideanSpace ℝ (Fin 2))
      (by change ((0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (0 : ℝ) = 0); norm_num)
    let v := EuclideanSpace.single (1 : Fin 2) (r / 2)
    have hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hzero := (hball hv).2
    have he : r / 2 = 0 := by simpa [v] using hzero
    exact (half_pos hr).ne' he

end AnalysisII.Chapter12

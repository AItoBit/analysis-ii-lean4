import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology ENNReal

namespace AnalysisII.Chapter12

/-- 12.1.11. A type synonym equipped with the zero-one distance. -/
def DiscreteMetric (α : Type*) := α

/-- The distance defining the discrete metric. -/
noncomputable def discreteDistance {α : Type*} (x y : DiscreteMetric α) : ℝ :=
  @ite ℝ (x = y) (Classical.propDecidable _) 0 1

noncomputable instance {α : Type*} : MetricSpace (DiscreteMetric α) := by
  classical
  letI : TopologicalSpace (DiscreteMetric α) := ⊥
  refine MetricSpace.ofDistTopology discreteDistance (fun x => if_pos rfl) (fun x y => ?_)
    (fun x y z => ?_) (fun s => ?_) (fun x y h => ?_)
  · simp only [discreteDistance, eq_comm]
  · by_cases hxy : x = y
    · simp [discreteDistance, hxy]
    · by_cases hyz : y = z
      · simp [discreteDistance, hyz]
      · by_cases hxz : x = z <;> norm_num [discreteDistance, hxy, hyz, hxz, Ne.symm hyz]
  · refine ⟨fun _ x hx => ⟨1, zero_lt_one, fun y hy => ?_⟩, fun _ => trivial⟩
    by_cases hxy : x = y
    · simpa only [← hxy] using hx
    · norm_num [discreteDistance, hxy] at hy
  · by_cases hxy : x = y
    · exact hxy
    · norm_num [discreteDistance, hxy] at h

/-- Exercise 12.1.11. The metric's distance is exactly the zero-one formula. -/
theorem discrete_dist {α : Type*} (x y : DiscreteMetric α) : dist x y = discreteDistance x y :=
  rfl

instance {α : Type*} : DiscreteTopology (DiscreteMetric α) := ⟨rfl⟩

/-- 12.1.19 and Exercise 12.1.13. -/
theorem discrete_tendsto_iff {α : Type*} {u : ℕ → DiscreteMetric α} {x : DiscreteMetric α} :
    Tendsto u atTop (𝓝 x) ↔ ∃ N : ℕ, ∀ n ≥ N, u n = x := by
  classical
  rw [Metric.tendsto_atTop]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 1 zero_lt_one
    refine ⟨N, fun n hn => ?_⟩
    by_contra hne
    have hd := hN n hn
    norm_num [discrete_dist, discreteDistance, hne] at hd
  · rintro ⟨N, hN⟩ ε hε
    exact ⟨N, fun n hn => by simpa [hN n hn] using hε⟩

/-- 12.2.8 and Exercise 12.2.1. Every set is clopen for the zero-one distance. -/
theorem discrete_clopen {α : Type*} (s : Set (DiscreteMetric α)) :
    IsOpen s ∧ IsClosed s :=
  ⟨isOpen_discrete _, isClosed_discrete _⟩

/-- Exercise 12.5.12(a). A Cauchy sequence is eventually constant. -/
instance {α : Type*} : CompleteSpace (DiscreteMetric α) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu 1 zero_lt_one
  refine ⟨u N, discrete_tendsto_iff.2 ⟨N, fun n hn => ?_⟩⟩
  by_contra hne
  have hd := hN n hn N le_rfl
  norm_num [discrete_dist, discreteDistance, hne] at hd

/-- Exercise 12.5.12(b). Compact subsets are exactly the finite subsets. -/
theorem discrete_compact_iff_finite {α : Type*} (s : Set (DiscreteMetric α)) :
    IsCompact s ↔ s.Finite :=
  isCompact_iff_finite

/-- Exercise 12.5.15. The tails of the discrete natural numbers have the
finite-intersection property but have empty intersection. -/
theorem finite_intersection_noncompact_counterexample :
    ∃ K : ℕ → Set (DiscreteMetric ℕ),
      (∀ i, IsClosed (K i)) ∧ (∀ F : Finset ℕ, (⋂ i ∈ F, K i).Nonempty) ∧
      (⋂ i, K i) = ∅ := by
  let K : ℕ → Set (DiscreteMetric ℕ) := fun i => {n | i ≤ (n : ℕ)}
  refine ⟨K, fun i => (discrete_clopen (K i)).2, fun F => ?_, ?_⟩
  · refine ⟨(F.sup id : ℕ), mem_iInter.2 fun i => mem_iInter.2 fun hi => ?_⟩
    exact Finset.le_sup (f := id) hi
  · apply eq_empty_iff_forall_not_mem.2
    intro n h
    let m : ℕ := n
    have hn : m + 1 ≤ m := mem_iInter.1 h (m + 1)
    exact (Nat.not_succ_le_self m) hn

section FiniteCoordinates

variable {ι : Type*} [Fintype ι]

/-- 12.1.6 and Exercise 12.1.6. Distance in the Euclidean metric. -/
theorem euclidean_distance_formula (x y : EuclideanSpace ℝ ι) :
    dist x y = Real.sqrt (∑ i, |x i - y i| ^ 2) := by
  simp only [PiLp.dist_eq_of_L2, Real.dist_eq]

/-- 12.1.7 and Exercise 12.1.7. Distance in the taxicab metric. -/
theorem taxicab_distance_formula (x y : PiLp 1 (fun _ : ι => ℝ)) :
    dist x y = ∑ i, |x i - y i| := by
  simp only [PiLp.dist_eq_of_L1, Real.dist_eq]

/-- 12.1.9 and Exercise 12.1.9. Distance in the supremum metric. -/
theorem sup_distance_formula (x y : ι → ℝ) :
    dist x y = ⨆ i, |x i - y i| := by
  let e : PiLp ∞ (fun _ : ι => ℝ) ≃ₗᵢ[ℝ] (ι → ℝ) := PiLp.equivₗᵢ (fun _ : ι => ℝ)
  rw [← e.symm.isometry.dist_eq, PiLp.dist_eq_iSup]
  rfl


omit [Fintype ι] in
/-- 12.1.18 and Exercise 12.1.12. This covers p = 1, 2, and infinity. -/
theorem finite_lp_tendsto_iff_coordinatewise (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {u : ℕ → PiLp p (fun _ : ι => ℝ)} {x : PiLp p (fun _ : ι => ℝ)} :
    Tendsto u atTop (𝓝 x) ↔ ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i)) := by
  let e := (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => ℝ)).toHomeomorph
  constructor
  · intro h
    exact tendsto_pi_nhds.1 (e.continuous.continuousAt.tendsto.comp h)
  · intro h
    have he : Tendsto (fun n => e (u n)) atTop (𝓝 (e x)) := tendsto_pi_nhds.2 h
    simpa only [Function.comp_def, e.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp he

/-- 12.5.7 and Exercise 12.5.3, for all finite-dimensional ℓp metrics with p ≥ 1. -/
theorem finite_lp_heine_borel (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Set (PiLp p (fun _ : ι => ℝ))) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- Exercise 12.1.5. Lagrange's identity with the double sum over ordered pairs. -/
theorem lagrange_identity (a b : ι → ℝ) :
    (∑ i, a i * b i) ^ 2 + (∑ i, ∑ j, (a i * b j - a j * b i) ^ 2) / 2 =
      (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  have hex (i j : ι) : (a i * b j - a j * b i) ^ 2 =
      a i ^ 2 * b j ^ 2 + b i ^ 2 * a j ^ 2 - 2 * (a i * b i) * (a j * b j) := by ring
  simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hcross : ∑ i, 2 * (a i * b i) * (∑ j, a j * b j) =
      2 * (∑ i, a i * b i) * (∑ j, a j * b j) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hcross]
  ring

/-- Exercise 12.1.5. Cauchy–Schwarz in the square-root form. -/
theorem finite_cauchy_schwarz (a b : ι → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).1
  rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- Exercise 12.1.5. The Euclidean triangle inequality in coordinates. -/
theorem finite_euclidean_triangle (a b : EuclideanSpace ℝ ι) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  simpa only [PiLp.norm_eq_of_L2, PiLp.add_apply, Real.norm_eq_abs, sq_abs] using norm_add_le a b

/-- Equation (12.1) and Exercise 12.1.8. -/
theorem finite_l1_l2_bounds (a : ι → ℝ) :
    Real.sqrt (∑ i, a i ^ 2) ≤ (∑ i, |a i|) ∧
    (∑ i, |a i|) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, a i ^ 2) := by
  constructor
  · have hs : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)).1
    rw [Real.sq_sqrt hs]
    simpa only [sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |a i|)
        (fun _ _ => abs_nonneg _)
  · have hpos : (0 : ℝ) ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, abs_of_nonneg hpos, sq_abs, mul_comm] using
      finite_cauchy_schwarz (fun i => |a i|) (fun _ => 1)

/-- Equation (12.2) and Exercise 12.1.10. -/
theorem finite_sup_l2_bounds (a : ι → ℝ) :
    ‖a‖ ≤ Real.sqrt (∑ i, a i ^ 2) ∧
    Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt (Fintype.card ι) * ‖a‖ := by
  constructor
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    have hs : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hs, Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · have hs : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [Real.sq_sqrt hs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      (∑ i, a i ^ 2) ≤ ∑ _i : ι, ‖a‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (a i), ← Real.norm_eq_abs]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 ((pi_norm_le_iff_of_nonneg (norm_nonneg a)).1 le_rfl i)
      _ = _ := by simp

end FiniteCoordinates

end AnalysisII.Chapter12

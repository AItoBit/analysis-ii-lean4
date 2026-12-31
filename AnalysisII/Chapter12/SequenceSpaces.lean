import AnalysisII.Chapter12.Models
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped ENNReal Topology

namespace AnalysisII.Chapter12

/-- Exercise 12.1.15. The same absolutely summable sequence in the supremum-norm space. -/
def l1AsSup (x : lp (fun _ : ℕ => ℝ) 1) : lp (fun _ : ℕ => ℝ) ∞ :=
  ⟨x, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨i, rfl⟩
    exact lp.norm_apply_le_norm one_ne_zero x i⟩⟩

theorem l1AsSup_injective : Function.Injective l1AsSup := by
  intro x y h
  apply lp.ext
  funext i
  change (l1AsSup x) i = (l1AsSup y) i
  rw [h]

/-- Exercise 12.1.15. The supremum distance on ℓ¹ is bounded by the ℓ¹ distance. -/
theorem l1AsSup_dist_le (x y : lp (fun _ : ℕ => ℝ) 1) :
    dist (l1AsSup x) (l1AsSup y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact lp.norm_le_of_forall_le (norm_nonneg _) (fun i =>
    lp.norm_apply_le_norm one_ne_zero (x - y) i)

/-- Exercise 12.1.15. Convergence in ℓ¹ implies convergence for the supremum distance. -/
theorem l1_tendsto_implies_sup {u : ℕ → lp (fun _ : ℕ => ℝ) 1} {x : lp (fun _ : ℕ => ℝ) 1}
    (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => l1AsSup (u n)) atTop (𝓝 (l1AsSup x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
  exact ⟨N, fun n hn => (l1AsSup_dist_le _ _).trans_lt (hN n hn)⟩

/-- The first n+1 coordinates are all 1/(n+1), with all later coordinates zero. -/
noncomputable def normalizedBlock (n : ℕ) : lp (fun _ : ℕ => ℝ) 1 :=
  ∑ i ∈ Finset.range (n + 1), lp.single 1 i ((n : ℝ) + 1)⁻¹

theorem normalizedBlock_norm (n : ℕ) : ‖normalizedBlock n‖ = 1 := by
  rw [normalizedBlock]
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  simpa [Real.norm_eq_abs, abs_of_pos h, abs_of_nonneg (inv_nonneg.mpr h.le), nsmul_eq_mul, h.ne'] using
    (lp.norm_sum_single (E := fun _ : ℕ => ℝ) hp (fun _ => ((n : ℝ) + 1)⁻¹)
      (Finset.range (n + 1)))

theorem normalizedBlock_sup_le (n : ℕ) :
    ‖l1AsSup (normalizedBlock n)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
  classical
  have h : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  refine lp.norm_le_of_forall_le h fun i => ?_
  change ‖(normalizedBlock n) i‖ ≤ _
  simp only [normalizedBlock, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Finset.sum_pi_single]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  split <;> simp [Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg h, h]

/-- Exercise 12.1.15. The normalized blocks converge in the supremum metric only. -/
theorem sup_convergent_not_l1_convergent :
    Tendsto (fun n => l1AsSup (normalizedBlock n)) atTop (𝓝 0) ∧
    ¬ ∃ x, Tendsto normalizedBlock atTop (𝓝 x) := by
  have hsup : Tendsto (fun n => l1AsSup (normalizedBlock n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [dist_zero_right]
    refine squeeze_zero (fun _ => norm_nonneg _) normalizedBlock_sup_le ?_
    have hnat : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (show StrictMono (fun n : ℕ => n + 1) from fun _ _ h => Nat.add_lt_add_right h 1).tendsto_atTop
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using tendsto_inv_atTop_zero.comp hnat
  refine ⟨hsup, ?_⟩
  rintro ⟨x, hx⟩
  have hzero : l1AsSup x = l1AsSup 0 := by
    have hz : l1AsSup 0 = 0 := rfl
    rw [hz]
    exact tendsto_nhds_unique (l1_tendsto_implies_sup hx) hsup
  have hxzero := l1AsSup_injective hzero
  subst x
  have hnorm := tendsto_iff_dist_tendsto_zero.1 hx
  simp only [dist_zero_right, normalizedBlock_norm] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-- The coordinate unit vectors used in Exercise 12.5.8. -/
noncomputable def unitVector (n : ℕ) : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 n 1

theorem unitVector_sep {n m : ℕ} (h : n ≠ m) : 1 ≤ dist (unitVector n) (unitVector m) := by
  rw [dist_eq_norm]
  have hi := lp.norm_apply_le_norm one_ne_zero (unitVector n - unitVector m) n
  simpa [unitVector, lp.coeFn_sub, lp.coeFn_single, Pi.single_eq_same,
    Pi.single_eq_of_ne h] using hi

/-- Exercise 12.5.8. The unit vectors form a closed, bounded, noncompact subset of ℓ¹. -/
theorem unit_vectors_closed_bounded_not_compact :
    IsClosed (range unitVector) ∧ Bornology.IsBounded (range unitVector) ∧
    ¬ IsCompact (range unitVector) := by
  have separated {m n} (h : dist (unitVector m) (unitVector n) < 1) : m = n := by
    by_contra hne
    exact (not_lt_of_ge (unitVector_sep hne)) h
  refine ⟨?_, ?_, ?_⟩
  · apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    classical
    choose j hj using hu
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
    have heq : ∀ᶠ n in atTop, u n = u N := by
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hd := hN n hn N le_rfl
      rw [← hj n, ← hj N] at hd
      rw [← hj n, ← hj N, separated hd]
    have hconst : Tendsto u atTop (𝓝 (u N)) := tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
    rw [← tendsto_nhds_unique hconst hlim]
    exact ⟨j N, hj N⟩
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [Metric.mem_closedBall, unitVector]
  · intro h
    obtain ⟨x, _, φ, hφ, hlim⟩ := h.isSeqCompact (fun n => mem_range_self n)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 zero_lt_one
    have he : φ N = φ (N + 1) := separated (hN N le_rfl (N + 1) (Nat.le_succ N))
    exact (hφ (Nat.lt_succ_self N)).ne he

end AnalysisII.Chapter12

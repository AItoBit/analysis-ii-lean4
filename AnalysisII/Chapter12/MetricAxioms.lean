import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace AnalysisII.Chapter12

/-- Exercise 12.1.3(a). The constant distance 1 violates only the diagonal axiom. -/
theorem metric_axiom_self_independent :
    ∃ d : Bool → Bool → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∃ x, d x x ≠ 0) ∧ (∀ x y, x ≠ y → 0 < d x y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) := by
  refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, ⟨false, one_ne_zero⟩,
    fun _ _ _ => zero_lt_one, fun _ _ => rfl, fun _ _ _ => ?_⟩
  norm_num

/-- Exercise 12.1.3(b). The zero distance violates only separation. -/
theorem metric_axiom_positive_independent :
    ∃ d : Bool → Bool → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      (∃ x y, x ≠ y ∧ ¬ 0 < d x y) ∧
      (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) := by
  refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl,
    ⟨false, true, Bool.false_ne_true, lt_irrefl _⟩, fun _ _ => rfl, fun _ _ _ => ?_⟩
  norm_num

private def directedDistance : Bool → Bool → ℝ
  | false, true => 1
  | true, false => 2
  | _, _ => 0

/-- Exercise 12.1.3(c). The directed distance on two points violates only symmetry. -/
theorem metric_axiom_symmetric_independent :
    ∃ d : Bool → Bool → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, x ≠ y → 0 < d x y) ∧
      (∃ x y, d x y ≠ d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) := by
  refine ⟨directedDistance, ?_, ?_, ?_, ⟨false, true, by norm_num [directedDistance]⟩, ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num [directedDistance]
  · intro x
    cases x <;> rfl
  · intro x y h
    cases x <;> cases y <;> simp_all [directedDistance]
  · intro x y z
    cases x <;> cases y <;> cases z <;> norm_num [directedDistance]

private def longEdgeDistance (x y : Fin 3) : ℝ :=
  if x = y then 0 else if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 3 else 1

/-- Exercise 12.1.3(d). A long edge of length 3 violates only the triangle axiom. -/
theorem metric_axiom_triangle_independent :
    ∃ d : Fin 3 → Fin 3 → ℝ,
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧ (∀ x y, x ≠ y → 0 < d x y) ∧
      (∀ x y, d x y = d y x) ∧ (∃ x y z, ¬ d x z ≤ d x y + d y z) := by
  refine ⟨longEdgeDistance, ?_, fun x => by simp [longEdgeDistance], ?_, ?_,
    ⟨0, 1, 2, by
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      norm_num [longEdgeDistance, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]⟩⟩
  · intro x y
    unfold longEdgeDistance
    split <;> try exact le_rfl
    split <;> norm_num
  · intro x y h
    rw [longEdgeDistance, if_neg h]
    split <;> norm_num
  · intro x y
    simp only [longEdgeDistance, @eq_comm _ y x, and_comm, or_comm]

end AnalysisII.Chapter12

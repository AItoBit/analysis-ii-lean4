import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Set Function
open scoped ENNReal BigOperators

namespace AnalysisII.Chapter18

private abbrev UnitInterval := Icc (0 : ℝ) 1
private abbrev SmallRational := Icc (-1 : ℚ) 1

/-- Two points in the unit interval are in the same class if their difference is rational. -/
private def rationalDifference : Setoid UnitInterval where
  r x y := ∃ q : ℚ, (x : ℝ) - y = q
  iseqv := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨q, hq⟩
      exact ⟨-q, by push_cast; linarith⟩
    · rintro x y z ⟨q, hq⟩ ⟨r, hr⟩
      exact ⟨q + r, by push_cast; linarith⟩

/-- One point of the unit interval from each rational-difference class meeting that interval. -/
noncomputable def vitaliSet : Set ℝ :=
  range (fun x : UnitInterval => ((Quotient.out (Quotient.mk rationalDifference x) :
    UnitInterval) : ℝ))

private theorem vitali_subset : vitaliSet ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨x, rfl⟩
  exact (Quotient.out (Quotient.mk rationalDifference x)).property

private theorem vitali_unique {x y : ℝ} (hx : x ∈ vitaliSet) (hy : y ∈ vitaliSet)
    {q : ℚ} (hq : x - y = q) : x = y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  subst x
  subst y
  let a' := Quotient.mk rationalDifference a
  let b' := Quotient.mk rationalDifference b
  have hh : rationalDifference.r a'.out b'.out := ⟨q, hq⟩
  have he : a' = b' := by
    calc
      a' = Quotient.mk rationalDifference a'.out := (Quotient.out_eq a').symm
      _ = Quotient.mk rationalDifference b'.out := Quotient.sound hh
      _ = b' := Quotient.out_eq b'
  exact congrArg (fun z : Quotient rationalDifference => (z.out : ℝ)) he

/-- The rational translates needed to cover the unit interval. -/
def vitaliTranslate (q : SmallRational) : Set ℝ :=
  (fun x => (q.1 : ℝ) + x) ⁻¹' vitaliSet

theorem vitali_translates_disjoint : Pairwise (Disjoint on vitaliTranslate) := by
  intro q r hqr
  refine Set.disjoint_left.mpr ?_
  intro x hq hr
  have h : (q.1 : ℝ) + x = (r.1 : ℝ) + x :=
    vitali_unique hq hr (q := q.1 - r.1) (by push_cast; ring)
  apply hqr
  apply Subtype.ext
  exact_mod_cast add_right_cancel h

theorem vitali_translates_cover :
    Icc (0 : ℝ) 1 ⊆ ⋃ q : SmallRational, vitaliTranslate q := by
  intro x hx
  let X : UnitInterval := ⟨x, hx⟩
  let Q := Quotient.mk rationalDifference X
  have h : rationalDifference.r Q.out X := Quotient.exact (Quotient.out_eq Q)
  obtain ⟨q, hq⟩ := h
  have hu := Q.out.property
  have hbound : q ∈ Icc (-1 : ℚ) 1 := by
    constructor
    · exact_mod_cast (show (-1 : ℝ) ≤ q by linarith [hu.1, hx.2])
    · exact_mod_cast (show (q : ℝ) ≤ 1 by linarith [hu.2, hx.1])
  refine mem_iUnion.mpr ⟨⟨q, hbound⟩, ⟨X, ?_⟩⟩
  change (Q.out : ℝ) = (q : ℝ) + x
  change (Q.out : ℝ) - x = (q : ℝ) at hq
  linarith

theorem vitali_translates_bounded :
    (⋃ q : SmallRational, vitaliTranslate q) ⊆ Icc (-1 : ℝ) 2 := by
  intro x hx
  obtain ⟨q, hq⟩ := mem_iUnion.mp hx
  have h := vitali_subset hq
  change (q.1 : ℝ) + x ∈ Icc (0 : ℝ) 1 at h
  have hlow : (-1 : ℝ) ≤ q.1 := by exact_mod_cast q.2.1
  have hhigh : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Proposition 18.3.1. A concrete countable disjoint family violating outer additivity. -/
theorem vitali_translates_not_additive :
    volume (⋃ q : SmallRational, vitaliTranslate q) ≠ ∑' q, volume (vitaliTranslate q) := by
  haveI : Infinite SmallRational := Set.Icc.infinite (by norm_num : (-1 : ℚ) < 1)
  have heq (q : SmallRational) : volume (vitaliTranslate q) = volume vitaliSet :=
    measure_preimage_add volume (q.1 : ℝ) vitaliSet
  intro h
  simp only [heq] at h
  by_cases hv : volume vitaliSet = 0
  · have hpos := measure_mono (μ := (volume : Measure ℝ)) vitali_translates_cover
    rw [h, hv, tsum_zero, Real.volume_Icc] at hpos
    norm_num at hpos
  · have hfin : volume (⋃ q : SmallRational, vitaliTranslate q) < ∞ :=
      lt_of_le_of_lt (measure_mono vitali_translates_bounded) (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top)
    rw [h, ENNReal.tsum_const_eq_top_of_ne_zero hv] at hfin
    exact (lt_irrefl ∞) hfin

/-- Exercise 18.4.5. This transversal is nonmeasurable even in completed Lebesgue measure. -/
theorem vitali_not_completed_measurable : ¬ NullMeasurableSet vitaliSet volume := by
  intro h
  apply vitali_translates_not_additive
  exact measure_iUnion₀ (vitali_translates_disjoint.mono fun _ _ hd => hd.aedisjoint)
    (fun q => h.preimage (measurePreserving_add_left volume (q.1 : ℝ)).quasiMeasurePreserving)

/-- Proposition 18.3.3. Some disjoint pair violates finite outer additivity. -/
theorem lebesgue_outer_not_finitely_additive :
    ∃ s t : Set ℝ, Disjoint s t ∧ volume (s ∪ t) ≠ volume s + volume t := by
  classical
  by_contra! h
  apply vitali_translates_not_additive
  apply le_antisymm (measure_iUnion_le vitaliTranslate)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hF : volume (⋃ q ∈ F, vitaliTranslate q) = ∑ q ∈ F, volume (vitaliTranslate q) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert q F hq hi =>
      simp only [Finset.set_biUnion_insert, Finset.sum_insert hq, ← hi]
      exact h (vitaliTranslate q) (⋃ r ∈ F, vitaliTranslate r)
        (Set.disjoint_iUnion₂_right.mpr fun r hr =>
          vitali_translates_disjoint (fun he => hq (he.symm ▸ hr)))
  rw [← hF]
  exact measure_mono (Set.iUnion₂_subset fun q _ => Set.subset_iUnion _ q)

end AnalysisII.Chapter18

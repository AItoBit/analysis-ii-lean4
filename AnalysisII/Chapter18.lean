import Mathlib.MeasureTheory.OuterMeasure.OfFunction
import Mathlib.Analysis.SpecificLimits.Basic
import AnalysisII.Chapter18.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace AnalysisII.Chapter18

/-- §18.1. The Lebesgue measure of a closed real interval is its length. -/
theorem lebesgue_measure_interval (a b : ℝ) :
    volume (Icc a b) = ENNReal.ofReal (b - a) :=
  Real.volume_Icc

/-- §18.2. An outer measure is countably subadditive. -/
theorem outer_measure_iUnion {X : Type*} (m : OuterMeasure X) (s : ℕ → Set X) :
    m (⋃ n, s n) ≤ ∑' n, m (s n) :=
  measure_iUnion_le (μ := m) s

/-- §18.4. Pairwise disjoint measurable sets satisfy countable additivity. -/
theorem measure_iUnion_disjoint {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : ℕ → Set X} (hm : ∀ n, MeasurableSet (s n)) (hd : Pairwise (Disjoint on s)) :
    μ (⋃ n, s n) = ∑' n, μ (s n) :=
  measure_iUnion hd hm

/-- §18.5. Continuous maps between metric spaces with Borel structures are measurable. -/
theorem measurable_of_continuous {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) : Measurable f :=
  hf.measurable

section Boxes

variable {ι : Type*} [Fintype ι]

/-- §18.1. The Lebesgue σ-algebra is the completion of the Borel σ-algebra. -/
abbrev CompletedLebesgueSpace (ι : Type*) [Fintype ι] :=
  NullMeasurableSpace (ι → ℝ) (volume : Measure (ι → ℝ))

/-- §18.1. Theorem 18.1.1. The completed finite-dimensional Lebesgue measure. -/
noncomputable def completedLebesgueMeasure : Measure (CompletedLebesgueSpace ι) :=
  (volume : Measure (ι → ℝ)).completion

/-- §18.1. Completing the measure leaves every outer volume unchanged. -/
theorem completedLebesgueMeasure_apply (s : Set (ι → ℝ)) :
    completedLebesgueMeasure s = volume s :=
  rfl

/-- §18.2. An open rectangular box with specified lower and upper endpoints. -/
def openBox (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi univ (fun i => Ioo (a i) (b i))

/-- §18.2. A closed rectangular box with specified lower and upper endpoints. -/
def closedBox (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi univ (fun i => Icc (a i) (b i))

/-- §18.2. Proposition 18.2.6. Closed boxes have the product of their side lengths. -/
theorem outer_volume_closed_box (a b : ι → ℝ) :
    (volume : Measure (ι → ℝ)).toOuterMeasure (closedBox a b) =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  change volume (closedBox a b) = _
  rw [closedBox, pi_univ_Icc]
  exact Real.volume_Icc_pi

/-- §18.2. Corollary 18.2.7. Open boxes have the product of their side lengths. -/
theorem outer_volume_open_box (a b : ι → ℝ) :
    (volume : Measure (ι → ℝ)).toOuterMeasure (openBox a b) =
      ∏ i, ENNReal.ofReal (b i - a i) :=
  Real.volume_pi_Ioo

/-- §18.1. Normalization of finite-dimensional volume. -/
theorem volume_unit_cube : volume (closedBox (0 : ι → ℝ) 1) = 1 := by
  change (volume : Measure (ι → ℝ)).toOuterMeasure (closedBox 0 1) = 1
  simp [outer_volume_closed_box]

/-- §18.1. Translation invariance, expressed using translation preimages. -/
theorem volume_translate_preimage (x : ι → ℝ) (s : Set (ι → ℝ)) :
    volume ((fun y => x + y) ⁻¹' s) = volume s :=
  measure_preimage_add volume x s

/-- §18.2. Lemma 18.2.5. Translation of arbitrary sets preserves outer volume. -/
theorem volume_translate_image (x : ι → ℝ) (s : Set (ι → ℝ)) :
    volume ((fun y => x + y) '' s) = volume s := by
  have heq : (fun y => x + y) '' s = (fun y => -x + y) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, ← add_assoc, neg_add_cancel, zero_add] using hy
    · intro hz
      refine ⟨-x + z, hz, ?_⟩
      change x + (-x + z) = z
      rw [← add_assoc, add_neg_cancel, zero_add]
  rw [heq, volume_translate_preimage]

/-- §18.4. Every open rectangular box is Borel. -/
theorem measurable_open_box (a b : ι → ℝ) : MeasurableSet (openBox a b) :=
  MeasurableSet.pi finite_univ.countable (fun _ _ => measurableSet_Ioo)

/-- §18.4. Every closed rectangular box is Borel. -/
theorem measurable_closed_box (a b : ι → ℝ) : MeasurableSet (closedBox a b) :=
  MeasurableSet.pi finite_univ.countable (fun _ _ => measurableSet_Icc)

/-- §18.4. Lemma 18.4.2. Coordinate half-spaces are Borel. -/
theorem measurable_coordinate_halfspace {κ : Type*} (i : κ) (c : ℝ) :
    MeasurableSet {x : κ → ℝ | c < x i} :=
  (measurable_pi_apply i) measurableSet_Ioi

/-- §18.2. Exercise 18.2.4. The open and closed cubes of side 1/q have volume q⁻ⁿ. -/
theorem volume_reciprocal_cubes (q : ℝ) :
    volume (openBox (0 : ι → ℝ) (fun _ => q⁻¹)) = ENNReal.ofReal (q⁻¹) ^ Fintype.card ι ∧
    volume (closedBox (0 : ι → ℝ) (fun _ => q⁻¹)) = ENNReal.ofReal (q⁻¹) ^ Fintype.card ι := by
  constructor
  · have h := outer_volume_open_box (0 : ι → ℝ) (fun _ => q⁻¹)
    simpa only [Measure.coe_toOuterMeasure, Pi.zero_apply, sub_zero, Finset.prod_const,
      Finset.card_univ] using h
  · have h := outer_volume_closed_box (0 : ι → ℝ) (fun _ => q⁻¹)
    simpa only [Measure.coe_toOuterMeasure, Pi.zero_apply, sub_zero, Finset.prod_const,
      Finset.card_univ] using h

/-- §18.4. Lemma 18.4.10. Every open set is a countable union of contained rational boxes. -/
theorem open_set_union_rational_boxes {U : Set (ι → ℝ)} (hU : IsOpen U) :
    U = ⋃ ab : {ab : (ι → ℚ) × (ι → ℚ) //
      openBox (fun i => (ab.1 i : ℝ)) (fun i => (ab.2 i : ℝ)) ⊆ U},
        openBox (fun i => (ab.1.1 i : ℝ)) (fun i => (ab.1.2 i : ℝ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have ha (i : ι) : x i - r < x i := sub_lt_self _ hr
    have hb (i : ι) : x i < x i + r := lt_add_of_pos_right _ hr
    choose a ha₁ ha₂ using fun i => exists_rat_btwn (ha i)
    choose b hb₁ hb₂ using fun i => exists_rat_btwn (hb i)
    have hsub : openBox (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ U := by
      intro y hy
      apply hball
      change dist y x < r
      apply (dist_pi_lt_iff hr).mpr
      intro i
      have hyi := mem_pi.mp hy i (mem_univ i)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hyi.1, ha₁ i], by linarith [hyi.2, hb₂ i]⟩
    exact mem_iUnion.mpr ⟨⟨(a, b), hsub⟩, mem_pi.mpr fun i _ => ⟨ha₂ i, hb₁ i⟩⟩
  · exact fun hx => by obtain ⟨ab, hab⟩ := mem_iUnion.mp hx; exact ab.2 hab

/-- Definition 18.2.3. One term of a countable box cover. Empty terms
allow finite covers, including in dimension zero. -/
def OpenBoxCoverTerm (ι : Type*) := Option ((ι → ℝ) × (ι → ℝ))

private def coverTermSet (t : OpenBoxCoverTerm ι) : Set (ι → ℝ) :=
  t.elim ∅ fun p => openBox p.1 p.2

private noncomputable def coverTermVolume (t : OpenBoxCoverTerm ι) : ℝ≥0∞ :=
  t.elim 0 fun p => ∏ i, ENNReal.ofReal (p.2 i - p.1 i)

private theorem coverTermVolume_eq_volume (t : OpenBoxCoverTerm ι) :
    volume (coverTermSet t) = coverTermVolume t := by
  cases t with
  | none => exact measure_empty
  | some p => exact outer_volume_open_box p.1 p.2

/-- Definition 18.2.3. The infimum of total volumes of countable open-box covers. -/
noncomputable def openBoxCoverInf (s : Set (ι → ℝ)) : ℝ≥0∞ :=
  ⨅ c : {c : ℕ → OpenBoxCoverTerm ι // s ⊆ ⋃ n, coverTermSet (c n)},
    ∑' n, coverTermVolume (c.val n)

/-- Countable subadditivity gives one direction of the comparison with volume. -/
theorem volume_le_openBoxCoverInf (s : Set (ι → ℝ)) :
    volume s ≤ openBoxCoverInf s := by
  refine le_iInf fun c => (measure_mono c.property).trans ?_
  simpa only [coverTermVolume_eq_volume] using
    (measure_iUnion_le (μ := (volume : Measure (ι → ℝ))) (fun n => coverTermSet (c.val n)))

/-- The box-cover definition gives the volume of every open box. -/
theorem openBoxCoverInf_openBox (a b : ι → ℝ) :
    openBoxCoverInf (openBox a b) = volume (openBox a b) := by
  refine le_antisymm ?_ (volume_le_openBoxCoverInf _)
  let c : ℕ → OpenBoxCoverTerm ι := fun n => if n = 0 then some (a, b) else none
  have hc : openBox a b ⊆ ⋃ n, coverTermSet (c n) := fun x hx =>
    mem_iUnion.mpr ⟨0, by simpa [c, coverTermSet] using hx⟩
  refine (iInf_le _ ⟨c, hc⟩).trans ?_
  rw [tsum_eq_single 0]
  · exact le_of_eq (coverTermVolume_eq_volume (some (a, b))).symm
  · intro n hn
    simp [c, hn, coverTermVolume]

theorem openBoxCoverInf_mono {s t : Set (ι → ℝ)} (h : s ⊆ t) :
    openBoxCoverInf s ≤ openBoxCoverInf t := by
  refine le_iInf fun c => ?_
  let d : {d : ℕ → OpenBoxCoverTerm ι // s ⊆ ⋃ n, coverTermSet (d n)} :=
    ⟨c.val, h.trans c.property⟩
  exact iInf_le (fun e => ∑' n, coverTermVolume (e.val n)) d

/-- Proposition 18.2.6. Closed boxes also have the expected volume under the
covering definition, by enlarging them by a vanishing amount. -/
theorem openBoxCoverInf_closedBox (a b : ι → ℝ) :
    openBoxCoverInf (closedBox a b) = volume (closedBox a b) := by
  refine le_antisymm ?_ (volume_le_openBoxCoverInf _)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht (i : ι) : Tendsto (fun n => ENNReal.ofReal ((b i + r n) - (a i - r n))) atTop
      (𝓝 (ENNReal.ofReal (b i - a i))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simpa only [add_zero, sub_zero] using
      ((tendsto_const_nhds (x := b i)).add hr).sub ((tendsto_const_nhds (x := a i)).sub hr)
  have hprod := ENNReal.tendsto_finset_prod_of_ne_top Finset.univ
    (fun i _ => ht i) (fun _ _ => ENNReal.ofReal_ne_top)
  change openBoxCoverInf (closedBox a b) ≤ (volume : Measure (ι → ℝ)).toOuterMeasure (closedBox a b)
  rw [outer_volume_closed_box]
  refine ge_of_tendsto (x := (atTop : Filter ℕ)) hprod (Eventually.of_forall fun n => ?_)
  let u := fun i => a i - r n
  let v := fun i => b i + r n
  have hn : 0 < r n := by dsimp [r]; positivity
  have hsub : closedBox a b ⊆ openBox u v := by
    intro x hx i hi
    have hh := hx i hi
    exact ⟨(sub_lt_self _ hn).trans_le hh.1, hh.2.trans_lt (lt_add_of_pos_right _ hn)⟩
  have hle := openBoxCoverInf_mono hsub
  rw [openBoxCoverInf_openBox] at hle
  exact hle.trans_eq (outer_volume_open_box u v)

private noncomputable def openBoxCost (s : Set (ι → ℝ)) : ℝ≥0∞ :=
  open Classical in
  if s ∈ Set.range (coverTermSet (ι := ι)) then volume s else ∞

/-- Proposition 18.2.5. The open-box covering formula is an outer measure,
so it has empty-set normalization, monotonicity and countable subadditivity. -/
noncomputable def openBoxOuterMeasure : OuterMeasure (ι → ℝ) :=
  OuterMeasure.ofFunction openBoxCost (by
    simp [openBoxCost, show (∅ : Set (ι → ℝ)) ∈ Set.range coverTermSet from ⟨none, rfl⟩])

theorem openBoxOuterMeasure_apply (s : Set (ι → ℝ)) :
    openBoxOuterMeasure s = openBoxCoverInf s := by
  classical
  have hc (t : OpenBoxCoverTerm ι) : openBoxCost (coverTermSet t) = coverTermVolume t := by
    rw [openBoxCost, if_pos (Set.mem_range_self t), coverTermVolume_eq_volume]
  change OuterMeasure.ofFunction openBoxCost _ s = openBoxCoverInf s
  rw [OuterMeasure.ofFunction_apply]
  apply le_antisymm
  · refine le_iInf fun c => ?_
    exact iInf_le_of_le (fun n => coverTermSet (c.val n)) (iInf_le_of_le c.property
      (by simp only [hc]; exact le_rfl))
  · refine le_iInf fun t => le_iInf fun ht => ?_
    by_cases h : ∀ n, t n ∈ Set.range (coverTermSet (ι := ι))
    · choose c hct using h
      have hh : s ⊆ ⋃ n, coverTermSet (c n) := by simpa only [hct] using ht
      refine (iInf_le _ ⟨c, hh⟩).trans ?_
      apply ENNReal.tsum_le_tsum
      intro n
      simp only [← hc, hct]
      exact le_rfl
    · push_neg at h
      obtain ⟨n, hn⟩ := h
      have he : openBoxCost (t n) = ∞ := by simp [openBoxCost, hn]
      exact le_top.trans (he ▸ ENNReal.le_tsum n)

end Boxes

section OuterMeasure

variable {X : Type*}

/-- §18.2. The elementary measure properties of the empty set and inclusion. -/
theorem outer_measure_empty_and_mono (m : OuterMeasure X) :
    m ∅ = 0 ∧ ∀ s t : Set X, s ⊆ t → m s ≤ m t :=
  ⟨m.empty, fun _ _ h => m.mono h⟩

/-- §18.2. Lemma 18.2.5. Finite subadditivity of an outer measure. -/
theorem outer_measure_finset_subadditive {ι : Type*}
    (m : OuterMeasure X) (I : Finset ι) (s : ι → Set X) :
    m (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, m (s i) :=
  measure_biUnion_finset_le I s

/-- §18.4. Definition 18.4.1. Testing Carathéodory measurability on arbitrary sets. -/
theorem caratheodory_criterion (m : OuterMeasure X) (s : Set X) :
    @MeasurableSet X m.caratheodory s ↔
      ∀ t : Set X, m t = m (t ∩ s) + m (t \ s) :=
  m.isCaratheodory_iff

end OuterMeasure

section Measure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- §18.2. Exercise 18.2.3(a). Continuity from below. -/
theorem measure_continuous_below {s : ℕ → Set X} (h : Monotone s) :
    Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (⋃ n, s n))) :=
  tendsto_measure_iUnion_atTop h

/-- §18.2. Exercise 18.2.3(b). Continuity from above. -/
theorem measure_continuous_above {s : ℕ → Set X} (h : Antitone s)
    (hm : ∀ n, NullMeasurableSet (s n) μ) (hfinite : μ (s 0) ≠ ∞) :
    Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (⋂ n, s n))) :=
  tendsto_measure_iInter_atTop hm h ⟨0, hfinite⟩

/-- §18.4. Lemma 18.4.4. Boolean operations preserve completed measurability. -/
theorem completed_boolean_operations {s t : Set X} (hs : NullMeasurableSet s μ)
    (ht : NullMeasurableSet t μ) :
    NullMeasurableSet sᶜ μ ∧ NullMeasurableSet (s ∩ t) μ ∧ NullMeasurableSet (s ∪ t) μ :=
  ⟨hs.compl, hs.inter ht, hs.union ht⟩

/-- §18.4. Lemma 18.4.4(b). The preimage of a translation preserves completed measurability. -/
theorem completed_volume_translate {ι : Type*} [Fintype ι]
    {s : Set (ι → ℝ)} (hs : NullMeasurableSet s volume) (a : ι → ℝ) :
    NullMeasurableSet ((fun x => a + x) ⁻¹' s) volume :=
  hs.preimage (measurePreserving_add_left volume a).quasiMeasurePreserving

/-- §18.4. Lemma 18.4.11. Open and closed sets belong to the completed Borel σ-algebra. -/
theorem volume_borel_property {ι : Type*} [Fintype ι] {s : Set (ι → ℝ)} :
    (IsOpen s → NullMeasurableSet s volume) ∧ (IsClosed s → NullMeasurableSet s volume) :=
  ⟨fun h => h.measurableSet.nullMeasurableSet, fun h => h.measurableSet.nullMeasurableSet⟩

/-- §18.4. A completed measurable set splits any set, including a nonmeasurable one. -/
theorem measure_split_at_nullMeasurable (s : Set X) {t : Set X}
    (ht : NullMeasurableSet t μ) : μ s = μ (s ∩ t) + μ (s \ t) :=
  (measure_inter_add_diff₀ s ht).symm

/-- §18.4. Definition 18.4.1. For σ-finite measures, the Carathéodory
condition characterizes the completed σ-algebra. -/
theorem completed_iff_caratheodory [SigmaFinite μ] (s : Set X) :
    NullMeasurableSet s μ ↔ @MeasurableSet X μ.toOuterMeasure.caratheodory s := by
  rw [caratheodory_criterion]
  constructor
  · intro hs t
    exact measure_split_at_nullMeasurable t hs
  · intro hs
    have hc (n : ℕ) : NullMeasurableSet (s ∩ spanningSets μ n) μ := by
      let T := toMeasurable μ (s ∩ spanningSets μ n)
      have hsub : s ∩ spanningSets μ n ⊆ T := subset_toMeasurable μ _
      have hT : MeasurableSet T := measurableSet_toMeasurable μ _
      have hTμ : μ T = μ (s ∩ spanningSets μ n) := measure_toMeasurable _
      have hfinite : μ T ≠ ∞ := by
        rw [hTμ]
        exact ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne
      let U := T ∩ spanningSets μ n
      have hsubU : s ∩ spanningSets μ n ⊆ U :=
        fun _ hx => ⟨hsub hx, hx.2⟩
      have hU : MeasurableSet U := hT.inter (measurableSet_spanningSets μ n)
      have hUi : U ∩ s = s ∩ spanningSets μ n := by
        ext x
        constructor
        · intro hx
          exact ⟨hx.2, hx.1.2⟩
        · intro hx
          exact ⟨hsubU hx, hx.1⟩
      have hUU : μ U = μ (s ∩ spanningSets μ n) := le_antisymm
        ((measure_mono inter_subset_left).trans_eq hTμ) (measure_mono hsubU)
      have hE : μ (U \ s) = 0 := by
        have hsplit : μ U = μ (U ∩ s) + μ (U \ s) := hs U
        rw [hUi, ← hUU] at hsplit
        have hUf : μ U ≠ ∞ := ne_top_of_le_ne_top hfinite (measure_mono inter_subset_left)
        apply (ENNReal.add_left_inj hUf).mp
        simpa only [zero_add, add_comm] using hsplit.symm
      have heq : U ∩ s = U \ (U \ s) := by ext x; simp [and_left_comm]
      rw [← hUi, heq]
      exact hU.nullMeasurableSet.diff (NullMeasurableSet.of_null hE)
    have hUnion : (⋃ n : ℕ, s ∩ spanningSets μ n) = s := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [← hUnion]
    exact NullMeasurableSet.iUnion hc

/-- §18.4. Lemma 18.4.5. Finite additivity after cutting by an arbitrary set. -/
theorem measure_finset_cut_additive {ι : Type*} (I : Finset ι) (s : ι → Set X) (A : Set X)
    (hm : ∀ i ∈ I, MeasurableSet (s i)) (hd : (↑I : Set ι).PairwiseDisjoint s) :
    μ (A ∩ ⋃ i ∈ I, s i) = ∑ i ∈ I, μ (A ∩ s i) := by
  have hu : MeasurableSet (⋃ i ∈ I, s i) :=
    MeasurableSet.biUnion I.countable_toSet hm
  have h := measure_biUnion_finset (μ := μ.restrict A) hd hm
  rw [Measure.restrict_apply hu, inter_comm] at h
  rw [h]
  exact Finset.sum_congr rfl fun i hi => by rw [Measure.restrict_apply (hm i hi), inter_comm]

/-- §18.4. Lemma 18.4.8. The disjoint union belongs to the completed σ-algebra and is additive. -/
theorem completed_countable_disjoint_additivity {ι : Type*} [Countable ι] {s : ι → Set X}
    (hm : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Disjoint on s)) :
    NullMeasurableSet (⋃ i, s i) μ ∧ μ (⋃ i, s i) = ∑' i, μ (s i) :=
  ⟨NullMeasurableSet.iUnion hm, measure_iUnion₀ (hd.mono fun _ _ h => h.aedisjoint) hm⟩

/-- §18.4. Corollary 18.4.7. Difference of nested measurable sets with finite subtrahend. -/
theorem measure_nested_difference {s t : Set X} (h : s ⊆ t)
    (hs : NullMeasurableSet s μ) (hfinite : μ s ≠ ∞) :
    μ (t \ s) = μ t - μ s :=
  measure_diff h hs hfinite

/-- §18.4. Lemma 18.4.9. Countable unions and intersections in the completed σ-algebra. -/
theorem completed_countable_union_inter {ι : Type*} [Countable ι] {s : ι → Set X}
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    NullMeasurableSet (⋃ i, s i) μ ∧ NullMeasurableSet (⋂ i, s i) μ :=
  ⟨NullMeasurableSet.iUnion hs, NullMeasurableSet.iInter hs⟩

/-- §18.4. Exercise 18.4.10. Subsets of null sets are null and measurable in the completion. -/
theorem completed_subset_null {s t : Set X} (h : s ⊆ t) (ht : μ t = 0) :
    μ s = 0 ∧ NullMeasurableSet s μ := by
  have hs : μ s = 0 := le_antisymm ((measure_mono h).trans_eq ht) bot_le
  exact ⟨hs, NullMeasurableSet.of_null hs⟩

/-- §18.5. Lemma 18.5.3. It suffices to test inverse images of open boxes. -/
theorem measurable_iff_open_boxes {ι : Type*} [Fintype ι] {f : X → ι → ℝ} :
    Measurable f ↔ ∀ a b, MeasurableSet (f ⁻¹' openBox a b) := by
  constructor
  · exact fun hf a b => hf (measurable_open_box a b)
  · intro hf
    apply measurable_of_isOpen
    intro U hU
    rw [open_set_union_rational_boxes hU, preimage_iUnion]
    exact MeasurableSet.iUnion fun ab => hf _ _

/-- §18.5. Lemma 18.5.5. A continuous map applied to a measurable map is measurable. -/
theorem measurable_continuous_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : X → ι → ℝ} {g : (ι → ℝ) → κ → ℝ} (hf : Measurable f) (hg : Continuous g) :
    Measurable (g ∘ f) :=
  hg.measurable.comp hf

/-- §18.5. Corollary 18.5.4. Measurability is coordinatewise. -/
theorem measurable_coordinates {ι : Type*} {f : X → ι → ℝ} :
    Measurable f ↔ ∀ i, Measurable (fun x => f x i) :=
  measurable_pi_iff

/-- §18.5. Corollary 18.5.6. Absolute value and truncations preserve measurability. -/
theorem measurable_truncations {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) ∧ Measurable (fun x => max (f x) 0) ∧
      Measurable (fun x => min (f x) 0) :=
  ⟨continuous_abs.measurable.comp hf, hf.max measurable_const, hf.min measurable_const⟩

/-- §18.5. Corollary 18.5.7. The pointwise arithmetic and lattice operations. -/
theorem measurable_binary_operations {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => f x + g x) ∧ Measurable (fun x => f x - g x) ∧
      Measurable (fun x => f x * g x) ∧ Measurable (fun x => f x / g x) ∧
      Measurable (fun x => max (f x) (g x)) ∧ Measurable (fun x => min (f x) (g x)) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, hf.div hg, hf.max hg, hf.min hg⟩

/-- §18.5. Lemma 18.5.8. The upper-ray test for measurability. -/
theorem measurable_iff_upper_ray {f : X → ℝ} :
    Measurable f ↔ ∀ a : ℝ, MeasurableSet (f ⁻¹' Ioi a) :=
  ⟨fun h _ => h measurableSet_Ioi, measurable_of_Ioi⟩

/-- §18.5. Lemma 18.5.10. Four countable operations on extended real functions. -/
theorem measurable_extended_extrema {f : ℕ → X → EReal}
    (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => ⨆ n, f n x) ∧ Measurable (fun x => ⨅ n, f n x) ∧
      Measurable (fun x => limsup (fun n => f n x) atTop) ∧
      Measurable (fun x => liminf (fun n => f n x) atTop) :=
  ⟨Measurable.iSup hf, Measurable.iInf hf, Measurable.limsup hf, Measurable.liminf hf⟩

/-- §18.5. Pointwise limits of real measurable functions are measurable. -/
theorem measurable_pointwise_limit {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hg)

/-- §18.5. Exercise 18.5.5. Modification on a null set preserves completed measurability. -/
theorem completed_measurable_congr {f g : X → ℝ} (hf : AEMeasurable f μ)
    (h : f =ᵐ[μ] g) : AEMeasurable g μ :=
  hf.congr h

end Measure

/-- §18.2. Exercise 18.2.2. The outer measure of a product is bounded by the product of outer measures. -/
theorem outer_volume_product_upper {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : Set (ι → ℝ)) (t : Set (κ → ℝ)) :
    volume (s ×ˢ t) ≤ volume s * volume t := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod_prod_le s t

/-- §18.2. Exercise 18.2.6. A countable unit interval would simultaneously have measure zero and one. -/
theorem real_unit_interval_not_countable : ¬ (Icc (0 : ℝ) 1).Countable := by
  intro h
  have hz := h.measure_zero (volume : Measure ℝ)
  rw [Real.volume_Icc] at hz
  norm_num at hz

/-- §18.4. Exercise 18.4.9. The unit square minus the rational pairs has full
area and empty interior. -/
theorem full_area_empty_interior :
    MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \
      (range (fun q : ℚ => (q : ℝ)) ×ˢ range (fun q : ℚ => (q : ℝ)))) ∧
    volume ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \
      (range (fun q : ℚ => (q : ℝ)) ×ˢ range (fun q : ℚ => (q : ℝ)))) = 1 ∧
    interior ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \
      (range (fun q : ℚ => (q : ℝ)) ×ˢ range (fun q : ℚ => (q : ℝ)))) = ∅ := by
  let Q : Set ℝ := range (fun q : ℚ => (q : ℝ))
  have hQ : Q.Countable := countable_range _
  change MeasurableSet ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (Q ×ˢ Q)) ∧
    volume ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (Q ×ˢ Q)) = 1 ∧
    interior ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (Q ×ˢ Q)) = ∅
  refine ⟨(measurableSet_Icc.prod measurableSet_Icc).diff (hQ.measurableSet.prod hQ.measurableSet), ?_, ?_⟩
  · have hz : volume (Q ×ˢ Q) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hQ.measure_zero volume, zero_mul]
    rw [measure_diff_null hz, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  · have hdQ : Dense Q := Rat.denseRange_cast
    have hd : Dense (Q ×ˢ Q) := hdQ.prod hdQ
    exact Set.Subset.antisymm ((interior_mono (diff_subset_compl _ _)).trans (by rw [hd.interior_compl]))
      (empty_subset _)


/-- Definition 18.5.9: rational upper thresholds generate extended-real
measurability, with both infinite values included. -/
theorem measurable_ereal_iff_rational_upper_rays {X : Type*} [MeasurableSpace X] {f : X → EReal} :
    Measurable f ↔ ∀ r : ℚ, MeasurableSet (f ⁻¹' Ioi ((r : ℝ) : EReal)) := by
  refine ⟨fun h _ => h measurableSet_Ioi, fun h => measurable_of_Ioi fun a => ?_⟩
  have he : f ⁻¹' Ioi a =
      ⋃ r : {r : ℚ // a < ((r : ℝ) : EReal)}, f ⁻¹' Ioi ((r.1 : ℝ) : EReal) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨r, hr⟩ => r.2.trans hr⟩
    obtain ⟨r, har, hrx⟩ := EReal.exists_rat_btwn_of_lt hx
    exact ⟨⟨r, har⟩, hrx⟩
  rw [he]
  exact MeasurableSet.iUnion fun r => h r.1

/-- Definition 18.5.9: the book's finite-real upper-threshold criterion
for extended-real-valued functions. -/
theorem measurable_ereal_iff_real_upper_rays {X : Type*} [MeasurableSpace X] {f : X → EReal} :
    Measurable f ↔ ∀ a : ℝ, MeasurableSet (f ⁻¹' Ioi (a : EReal)) :=
  ⟨fun h _ => h measurableSet_Ioi,
    fun h => measurable_ereal_iff_rational_upper_rays.mpr fun r => h (r : ℝ)⟩

end AnalysisII.Chapter18

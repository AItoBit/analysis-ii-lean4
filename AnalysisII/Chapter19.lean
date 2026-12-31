import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace AnalysisII.Chapter19

local infixr:25 " →ₛ " => SimpleFunc

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- §19.2. The monotone convergence theorem for measurable nonnegative functions. -/
theorem monotone_convergence {f : ℕ → X → ℝ≥0∞}
    (hm : ∀ n, Measurable (f n)) (h : Monotone f) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup hm h

/-- §19.3. Linearity of integration for a sum of absolutely integrable real functions. -/
theorem integral_add_of_integrable {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

/-- §19.5. Tonelli for nonnegative functions on a product space. -/
theorem tonelli {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  lintegral_prod f hf.aemeasurable

/-- §19.5. Fubini for absolutely integrable real functions on a product space. -/
theorem fubini {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

/-- §19.3. An integrable bound permits passing the limit through the integral. -/
theorem dominated_convergence {F : ℕ → X → ℝ} {f bound : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence bound hm hb hbound h

/-- §19.1. Lemma 19.1.3. Real simple functions are closed under addition and scalar multiplication. -/
theorem simple_linear_operations (f g : X →ₛ ℝ) (c : ℝ) :
    (∃ h : X →ₛ ℝ, ∀ x, h x = f x + g x) ∧
      (∃ h : X →ₛ ℝ, ∀ x, h x = c * f x) :=
  ⟨⟨f + g, fun _ => rfl⟩, ⟨c • f, fun _ => rfl⟩⟩

/-- §19.1. Lemma 19.1.4. The value fibers give a disjoint indicator expansion. -/
theorem simple_fiber_expansion (f : X →ₛ ℝ) :
    (∀ y : ℝ, MeasurableSet (f ⁻¹' {y})) ∧
      Pairwise (Disjoint on fun y : ℝ => f ⁻¹' {y}) ∧
      ∀ x, f x = ∑ y ∈ f.range, (f ⁻¹' {y}).indicator (fun _ => y) x := by
  classical
  refine ⟨f.measurableSet_fiber, ?_, ?_⟩
  · intro y z hyz
    refine Set.disjoint_left.mpr ?_
    intro x hxy hxz
    exact hyz ((Set.mem_singleton_iff.mp hxy).symm.trans (Set.mem_singleton_iff.mp hxz))
  · intro x
    symm
    calc
      _ = (f ⁻¹' {f x}).indicator (fun _ => f x) x := by
        apply Finset.sum_eq_single (f x)
        · intro y _ hy
          exact Set.indicator_of_not_mem (s := f ⁻¹' ({y} : Set ℝ)) (fun hx => hy (Set.mem_singleton_iff.mp hx).symm) (fun _ => y)
        · intro hx
          exact (hx (f.mem_range_self x)).elim
      _ = f x := Set.indicator_of_mem (s := f ⁻¹' ({f x} : Set ℝ)) (Set.mem_preimage.mpr (Set.mem_singleton (f x))) (fun _ => f x)

/-- §19.1. Lemma 19.1.5. Increasing approximation by finite-valued measurable functions. -/
theorem measurable_simple_approximation {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∃ s : ℕ → X →ₛ ℝ≥0∞,
      Monotone s ∧ (∀ n x, s n x < ∞) ∧ ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x)) :=
  ⟨SimpleFunc.eapprox f, SimpleFunc.monotone_eapprox f,
    SimpleFunc.eapprox_lt_top f, SimpleFunc.tendsto_eapprox hf⟩

/-- §19.1. Definition 19.1.6. Integration of a nonnegative simple function by its value fibers. -/
theorem simple_integral_by_fibers (f : X →ₛ ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑ c ∈ f.range, c * μ (f ⁻¹' {c}) :=
  f.lintegral_eq_lintegral μ

/-- §19.1. Lemma 19.1.9. Weighted indicators integrate to weighted measures. -/
theorem lintegral_weighted_indicators {ι : Type*} (I : Finset ι) (s : ι → Set X)
    (c : ι → ℝ≥0∞) (hs : ∀ i ∈ I, MeasurableSet (s i)) :
    (∫⁻ x, ∑ i ∈ I, (s i).indicator (fun _ => c i) x ∂μ) =
      ∑ i ∈ I, c i * μ (s i) := by
  rw [lintegral_finset_sum I (fun i hi => measurable_const.indicator (hs i hi))]
  exact Finset.sum_congr rfl fun i hi => lintegral_indicator_const (hs i hi) (c i)

/-- §19.2. Definition 19.2.2. The lower integral as a supremum of simple integrals. -/
theorem lintegral_as_simple_supremum (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ⨆ (s : X →ₛ ℝ≥0∞) (_ : ⇑s ≤ f), s.lintegral μ :=
  lintegral_def μ f

/-- §19.2. Proposition 19.2.6(a). The zero criterion. -/
theorem lintegral_zero_iff {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0 :=
  lintegral_eq_zero_iff hf

/-- §19.2. Proposition 19.2.6(b). Nonnegative scalar multiplication. -/
theorem lintegral_scale {f : X → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    (∫⁻ x, c * f x ∂μ) = c * ∫⁻ x, f x ∂μ :=
  lintegral_const_mul c hf

/-- §19.2. Proposition 19.2.6(c,d). Order and almost-everywhere agreement. -/
theorem lintegral_order_and_congr {f g : X → ℝ≥0∞} :
    (f ≤ᵐ[μ] g → (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ) ∧
    (f =ᵐ[μ] g → (∫⁻ x, f x ∂μ) = ∫⁻ x, g x ∂μ) :=
  ⟨lintegral_mono_ae, lintegral_congr_ae⟩

/-- §19.2. Proposition 19.2.6(e). Restriction equals integration of the indicator. -/
theorem lintegral_restrict_indicator {s : Set X} (hs : MeasurableSet s) (f : X → ℝ≥0∞) :
    (∫⁻ x, s.indicator f x ∂μ) = ∫⁻ x in s, f x ∂μ :=
  lintegral_indicator hs f

/-- §19.2. Lemma 19.2.10. Additivity of the nonnegative integral. -/
theorem lintegral_add_measurable {f g : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x + g x ∂μ) = (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ :=
  lintegral_add_left hf g

/-- §19.2. Exercise 19.2.2. Superadditivity without the measurability assumptions. -/
theorem lintegral_superadditive (f g : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x + g x ∂μ :=
  le_lintegral_add f g

/-- §19.2. Corollary 19.2.11. Integration commutes with countable nonnegative sums. -/
theorem lintegral_countable_sum {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∑' i, f i x ∂μ) = ∑' i, ∫⁻ x, f i x ∂μ :=
  lintegral_tsum (fun i => (hf i).aemeasurable)

/-- §19.2. Lemma 19.2.13. Fatou's lemma. -/
theorem fatou_nonnegative {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

/-- §19.2. Lemma 19.2.14. A finite integral forces almost-everywhere finiteness. -/
theorem finite_lintegral_finite_ae {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ x, f x ∂μ) ≠ ∞) : ∀ᵐ x ∂μ, f x < ∞ :=
  ae_lt_top hf hfin

/-- §19.2. Lemma 19.2.15. First Borel–Cantelli lemma. -/
theorem borel_cantelli_first {s : ℕ → Set X} (hs : ∑' n, μ (s n) ≠ ∞) :
    μ (limsup s atTop) = 0 ∧ ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ s n :=
  ⟨measure_limsup_atTop_eq_zero hs, ae_eventually_not_mem hs⟩

/-- §19.2. Exercise 19.2.10 on a finite measure space. -/
theorem egorov_finite_space [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, MeasurableSet t ∧ μ t ≤ ENNReal.ofReal ε ∧ TendstoUniformlyOn f g atTop tᶜ :=
  tendstoUniformlyOn_of_ae_tendsto' (fun n => (hf n).stronglyMeasurable) hg.stronglyMeasurable ht hε

/-- §19.2. The unrestricted real-line formulation of Exercise 19.2.10 is false.
Any exceptional set yielding uniform convergence for these indicators contains an infinite ray. -/
theorem egorov_unrestricted_real_counterexample :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Measurable (f n)) ∧ (∀ n x, 0 ≤ f n x) ∧
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) ∧
      ∀ s : Set ℝ, volume s ≠ ∞ → ¬ TendstoUniformlyOn f (fun _ => 0) atTop sᶜ := by
  classical
  let f (n : ℕ) : ℝ → ℝ := (Ici (n : ℝ)).indicator (fun _ => 1)
  refine ⟨f, fun n => measurable_const.indicator measurableSet_Ici, ?_, ?_, ?_⟩
  · intro n x
    by_cases hx : x ∈ Ici (n : ℝ)
    · simp [f, indicator_of_mem hx]
    · simp [f, indicator_of_not_mem hx]
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt x
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.mpr ⟨N, fun n hn => by
      have h := hN.trans_le (Nat.cast_le.mpr hn)
      exact (indicator_of_not_mem (not_le.mpr h) _).symm⟩
  · intro s hs ht
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one)
    have hsub : Ici (N : ℝ) ⊆ s := by
      intro x hx
      by_cases hn : x ∈ s
      · exact hn
      · exfalso
        have hh := hN N le_rfl x (mem_compl hn)
        change dist (0 : ℝ) (f N x) < 1 at hh
        norm_num [f, indicator_of_mem hx, Real.dist_eq] at hh
    have := measure_mono (μ := (volume : Measure ℝ)) hsub
    rw [Real.volume_Ici] at this
    exact hs (top_le_iff.mp this)

/-- §19.2. Exercise 19.2.11. The diagonal indicator has unit row sums, but
each fixed column eventually vanishes. -/
theorem diagonal_series_counterexample :
    ∃ f : ℕ → ℕ → ℝ, (∀ n m, 0 ≤ f n m ∧ f n m ≤ 1) ∧
      (∀ n, HasSum (f n) 1) ∧ (∀ m, Tendsto (fun n => f n m) atTop (𝓝 0)) := by
  let f (n m : ℕ) : ℝ := if m = n then 1 else 0
  refine ⟨f, fun n m => ?_, fun n => ?_, fun m => ?_⟩
  · unfold f
    split <;> norm_num
  · simpa only [f] using (hasSum_ite_eq n (1 : ℝ))
  · apply tendsto_const_nhds.congr'
    exact eventually_atTop.mpr ⟨m + 1, fun n hn => by simp [f, Nat.ne_of_lt (by omega : m < n)]⟩

/-- §19.3. Definition 19.3.1. Absolute integrability for measurable real functions. -/
theorem integrable_iff_abs_integral_finite {f : X → ℝ} (hf : Measurable f) :
    Integrable f μ ↔ (∫⁻ x, ENNReal.ofReal |f x| ∂μ) < ∞ := by
  rw [Integrable, hasFiniteIntegral_iff_norm]
  exact and_iff_right hf.aestronglyMeasurable

/-- §19.3. Definition 19.3.2. The signed integral is the difference of the two parts. -/
theorem integral_as_signed_parts {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal -
      (∫⁻ x, ENNReal.ofReal (-f x) ∂μ).toReal :=
  integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf

/-- §19.3. Proposition 19.3.3(a). Arbitrary real scaling of the signed integral. -/
theorem signed_integral_scale {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    Integrable (fun x => c * f x) μ ∧ (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ :=
  ⟨hf.const_mul c, integral_const_mul c f⟩

/-- §19.3. Proposition 19.3.3(c,d). Monotonicity and almost-everywhere congruence. -/
theorem signed_integral_order_and_congr {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (f ≤ᵐ[μ] g → (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ) ∧
    (f =ᵐ[μ] g → (∫ x, f x ∂μ) = ∫ x, g x ∂μ) :=
  ⟨integral_mono_ae hf hg, integral_congr_ae⟩

/-- §19.3. Exercise 19.3.1. Triangle inequality for the signed integral. -/
theorem abs_integral_le_integral_abs (f : X → ℝ) :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ :=
  norm_integral_le_integral_norm f

/-- §19.3. Exercise 19.3.3. Ordered integrable functions with equal integrals agree almost everywhere. -/
theorem ae_eq_of_ordered_equal_integrals {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : f ≤ᵐ[μ] g) (heq : (∫ x, f x ∂μ) = ∫ x, g x ∂μ) :
    f =ᵐ[μ] g := by
  have hn : 0 ≤ᵐ[μ] (g - f) := hle.mono (fun _ hx => sub_nonneg.mpr hx)
  have hz : (∫ x, (g - f) x ∂μ) = 0 := by
    rw [integral_sub' hg hf, heq, sub_self]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hf)).mp hz] with x hx
  exact (sub_eq_zero.mp hx).symm

/-- §19.3. Lemma 19.3.6. Integrable upper and lower bounds with arbitrarily
small integral gaps force integrability, even without initially assuming measurability. -/
theorem integrable_of_squeezing_approximations {f : X → ℝ} {a b : ℕ → X → ℝ}
    (ha : ∀ n, Integrable (a n) μ) (hb : ∀ n, Integrable (b n) μ)
    (hma : ∀ n, Measurable (a n)) (hmb : ∀ n, Measurable (b n))
    (hle : ∀ n x, a n x ≤ f x) (hge : ∀ n x, f x ≤ b n x)
    (hgap : ∀ ε : ℝ, 0 < ε → ∃ n, (∫ x, b n x ∂μ) - (∫ x, a n x ∂μ) < ε) :
    Integrable f μ := by
  let L : X → ℝ := fun x => ⨆ n, a n x
  let U : X → ℝ := fun x => ⨅ n, b n x
  have haBound (x : X) : BddAbove (range (fun n => a n x)) :=
    ⟨f x, by rintro _ ⟨n, rfl⟩; exact hle n x⟩
  have hbBound (x : X) : BddBelow (range (fun n => b n x)) :=
    ⟨f x, by rintro _ ⟨n, rfl⟩; exact hge n x⟩
  have haL (n : ℕ) (x : X) : a n x ≤ L x := le_ciSup (haBound x) n
  have hUb (n : ℕ) (x : X) : U x ≤ b n x := ciInf_le (hbBound x) n
  have hLf (x : X) : L x ≤ f x := ciSup_le fun n => hle n x
  have hfU (x : X) : f x ≤ U x := le_ciInf fun n => hge n x
  have hLU (x : X) : L x ≤ U x := (hLf x).trans (hfU x)
  have hI : Integrable (fun x => |a 0 x| + |b 0 x|) μ :=
    ((ha 0).abs).add (hb 0).abs
  have norm_bound (g : X → ℝ) (hg₁ : ∀ x, a 0 x ≤ g x) (hg₂ : ∀ x, g x ≤ b 0 x) :
      ∀ᵐ x ∂μ, ‖g x‖ ≤ |a 0 x| + |b 0 x| :=
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨
        by linarith [hg₁ x, neg_abs_le (a 0 x), abs_nonneg (b 0 x)],
        by linarith [hg₂ x, le_abs_self (b 0 x), abs_nonneg (a 0 x)]⟩
  have hIL : Integrable L μ :=
    hI.mono' (Measurable.iSup hma).aestronglyMeasurable
      (norm_bound L (haL 0) fun x => (hLU x).trans (hUb 0 x))
  have hIU : Integrable U μ :=
    hI.mono' (Measurable.iInf hmb).aestronglyMeasurable
      (norm_bound U (fun x => (haL 0 x).trans (hLU x)) (hUb 0))
  have hint : (∫ x, U x ∂μ) ≤ ∫ x, L x ∂μ := by
    by_contra! h
    obtain ⟨n, hn⟩ := hgap _ (sub_pos.mpr h)
    have h₁ := integral_mono hIU (hb n) (hUb n)
    have h₂ := integral_mono (ha n) hIL (haL n)
    linarith
  have hLUae : L =ᵐ[μ] U :=
    ae_eq_of_ordered_equal_integrals hIL hIU (Eventually.of_forall hLU)
      (le_antisymm (integral_mono hIL hIU hLU) hint)
  apply hIL.congr
  exact hLUae.mono fun x hx => le_antisymm (hLf x) ((hfU x).trans_eq hx.symm)

/-- §19.4. The integral of an interval step function is its usual fiber sum. -/
theorem interval_step_integral_sum (a b : ℝ) (s : ℝ →ₛ ℝ) :
    (∫ x in Ioc a b, s x) =
      ∑ c ∈ s.range, (volume.restrict (Ioc a b)).real (s ⁻¹' {c}) * c := by
  exact_mod_cast s.integral_eq_sum s.integrable_of_isFiniteMeasure

/-- §19.4. Proposition 19.4.1 in the step-function squeeze formulation.
The upper and lower simple functions have integrals arbitrarily near the same
real number. In the Darboux construction these are the step functions of the
upper and lower sums, whose integrals are their finite fiber sums. -/
theorem interval_integral_of_step_brackets (a b A : ℝ) (f : ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l u : ℝ →ₛ ℝ,
      (∀ x, l x ≤ (Ioc a b).indicator f x) ∧
      (∀ x, (Ioc a b).indicator f x ≤ u x) ∧
      A - ε ≤ (∫ x in Ioc a b, l x) ∧ (∫ x in Ioc a b, u x) ≤ A + ε) :
    IntegrableOn f (Ioc a b) ∧ (∫ x in Ioc a b, f x) = A := by
  choose l u hl hu hL hU using fun n : ℕ =>
    h (1 / ((n : ℝ) + 1)) (by positivity)
  have hlI (n : ℕ) : IntegrableOn (l n) (Ioc a b) :=
    (l n).integrable_of_isFiniteMeasure
  have huI (n : ℕ) : IntegrableOn (u n) (Ioc a b) :=
    (u n).integrable_of_isFiniteMeasure
  have hi : IntegrableOn ((Ioc a b).indicator f) (Ioc a b) := by
    refine integrable_of_squeezing_approximations hlI huI (fun n => (l n).measurable)
      (fun n => (u n).measurable) hl hu ?_
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    exact ⟨n, by linarith [hL n, hU n]⟩
  have hlim : (∫ x in Ioc a b, (Ioc a b).indicator f x) = A := by
    apply le_antisymm
    · by_contra! hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have hmono := integral_mono hi (huI n) (hu n)
      linarith [hU n]
    · by_contra! hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hmono := integral_mono (hlI n) hi (hl n)
      linarith [hL n]
  have hae : (Ioc a b).indicator f =ᵐ[volume.restrict (Ioc a b)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => indicator_of_mem hx f)
  exact ⟨hi.congr hae, (integral_congr_ae hae).symm.trans hlim⟩

/-- §19.5. Theorem 19.5.1. Both families of sections are integrable almost everywhere.
Both iterated integrals are integrable, and both equal the product integral. -/
theorem fubini_sections_and_both_orders {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) ∧
    Integrable (fun x => ∫ y, f (x, y) ∂ν) μ ∧
    Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = (∫ y, ∫ x, f (x, y) ∂μ ∂ν) :=
  ⟨hf.prod_right_ae, hf.prod_left_ae, hf.integral_prod_left, hf.integral_prod_right,
    integral_prod f hf, integral_prod_symm f hf⟩


/-- The moving unit bump from §19.2. The index zero gives the same
counterexample with the initial bump on [0,1). -/
noncomputable def movingUnitBump (n : ℕ) : ℝ → ℝ :=
  (Ico (n : ℝ) ((n : ℝ) + 1)).indicator (fun _ => 1)

private theorem movingUnitBump_integrable (n : ℕ) : Integrable (movingUnitBump n) := by
  rw [movingUnitBump, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const.mpr (Or.inr measure_Ico_lt_top)

theorem movingUnitBump_integral (n : ℕ) : (∫ x, movingUnitBump n x) = 1 := by
  rw [movingUnitBump, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one]
  rw [Measure.real, Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- §19.2. Pointwise limits alone need not preserve the value of the integral. -/
theorem movingUnitBump_pointwise_zero (x : ℝ) :
    Tendsto (fun n => movingUnitBump n x) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop N] with n hn
  have hx : x < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  exact (indicator_of_not_mem (fun h => not_le_of_gt hx h.1) _).symm

/-- Exercise 19.2.4. The integral of each signed difference is zero,
although the integral of the pointwise limit of its partial sums is one. -/
theorem signed_moving_bumps_interchange_fails :
    let f := fun (n : ℕ) (x : ℝ) => movingUnitBump n x - movingUnitBump (n + 1) x
    (∀ n, (∫ x, f n x) = 0) ∧
      (∀ x, Tendsto (fun N => ∑ n ∈ Finset.range N, f n x) atTop (𝓝 (movingUnitBump 0 x))) ∧
      (∫ x, movingUnitBump 0 x) = 1 := by
  dsimp only
  refine ⟨fun n => ?_, fun x => ?_, movingUnitBump_integral 0⟩
  · rw [integral_sub (movingUnitBump_integrable n) (movingUnitBump_integrable (n + 1)),
      movingUnitBump_integral, movingUnitBump_integral, sub_self]
  · simp only [Finset.sum_range_sub']
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := movingUnitBump 0 x)).sub (movingUnitBump_pointwise_zero x)


/-- Exercise 19.2.9. A geometric bound on the nonnegative integrals gives
pointwise convergence to zero off a measurable null set. The exercise
uses ratio 1/4 and begins its sequence at index one. -/
theorem geometric_lintegral_bound_null_exception {f : ℕ → X → ℝ≥0∞}
    {r : ℝ≥0∞} (hr : r < 1) (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n, (∫⁻ x, f n x ∂μ) ≤ r ^ (n + 1)) :
    ∃ E : Set X, MeasurableSet E ∧ μ E = 0 ∧
      ∀ x ∉ E, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  let S : X → ℝ≥0∞ := fun x => ∑' n, f n x
  have hS : Measurable S := Measurable.ennreal_tsum hf
  have hint : (∫⁻ x, S x ∂μ) ≠ ∞ := by
    change (∫⁻ x, ∑' n, f n x ∂μ) ≠ ∞
    rw [lintegral_countable_sum hf]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (hr.trans ENNReal.one_lt_top).ne
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  let E := S ⁻¹' {∞}
  refine ⟨E, hS (measurableSet_singleton ∞), ?_, fun x hx => ?_⟩
  · have ha : ∀ᵐ x ∂μ, S x ≠ ∞ := (ae_lt_top hS hint).mono fun _ h => h.ne
    simpa only [E, Set.preimage, mem_singleton_iff, not_not] using (ae_iff.mp ha)
  · exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx


/-- Definition 19.3.5. Take the infimum over integrable measurable pointwise majorants. -/
noncomputable def upperLebesgueIntegral (μ : Measure X) (f : X → ℝ) : EReal :=
  ⨅ g : {g : X → ℝ // Measurable g ∧ Integrable g μ ∧ ∀ x, f x ≤ g x},
    ((∫ x, g.val x ∂μ : ℝ) : EReal)

/-- Definition 19.3.5. Take the supremum over integrable measurable pointwise minorants. -/
noncomputable def lowerLebesgueIntegral (μ : Measure X) (f : X → ℝ) : EReal :=
  ⨆ g : {g : X → ℝ // Measurable g ∧ Integrable g μ ∧ ∀ x, g x ≤ f x},
    ((∫ x, g.val x ∂μ : ℝ) : EReal)

theorem lowerLebesgueIntegral_le_upper (f : X → ℝ) :
    lowerLebesgueIntegral μ f ≤ upperLebesgueIntegral μ f :=
  iSup_le fun l => le_iInf fun u => EReal.coe_le_coe_iff.mpr
    (integral_mono l.property.2.1 u.property.2.1 fun x =>
      (l.property.2.2 x).trans (u.property.2.2 x))

theorem lebesgueIntegral_eq_extrema_of_measurable_integrable {f : X → ℝ}
    (hm : Measurable f) (hi : Integrable f μ) :
    lowerLebesgueIntegral μ f = (∫ x, f x ∂μ : ℝ) ∧
      upperLebesgueIntegral μ f = (∫ x, f x ∂μ : ℝ) := by
  have hw : Measurable f ∧ Integrable f μ ∧ ∀ x, f x ≤ f x :=
    ⟨hm, hi, fun _ => le_rfl⟩
  have hl : (∫ x, f x ∂μ : ℝ) ≤ lowerLebesgueIntegral μ f :=
    le_iSup (fun g : {g : X → ℝ // Measurable g ∧ Integrable g μ ∧ ∀ x, g x ≤ f x} =>
      ((∫ x, g.val x ∂μ : ℝ) : EReal)) ⟨f, hw⟩
  have hu : upperLebesgueIntegral μ f ≤ (∫ x, f x ∂μ : ℝ) :=
    iInf_le (fun g : {g : X → ℝ // Measurable g ∧ Integrable g μ ∧ ∀ x, f x ≤ g x} =>
      ((∫ x, g.val x ∂μ : ℝ) : EReal)) ⟨f, hw⟩
  have h := lowerLebesgueIntegral_le_upper (μ := μ) f
  exact ⟨le_antisymm (h.trans hu) hl, le_antisymm hu (hl.trans h)⟩

/-- Lemma 19.3.6. A common finite upper and lower value gives absolute
integrability and identifies the integral. The initial function can be arbitrary. -/
theorem integrable_of_equal_finite_lebesgue_extrema {f : X → ℝ} {r : ℝ}
    (hl : lowerLebesgueIntegral μ f = r) (hu : upperLebesgueIntegral μ f = r) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = r := by
  have hl' (n : ℕ) : ∃ a : X → ℝ, Measurable a ∧ Integrable a μ ∧
      (∀ x, a x ≤ f x) ∧ r - 1 / ((n : ℝ) + 1) < ∫ x, a x ∂μ := by
    have hc : ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < lowerLebesgueIntegral μ f := by
      rw [hl, EReal.coe_lt_coe_iff]
      exact sub_lt_self _ (by positivity)
    obtain ⟨l, h⟩ := lt_iSup_iff.mp hc
    exact ⟨l.val, l.property.1, l.property.2.1, l.property.2.2, EReal.coe_lt_coe_iff.mp h⟩
  have hu' (n : ℕ) : ∃ b : X → ℝ, Measurable b ∧ Integrable b μ ∧
      (∀ x, f x ≤ b x) ∧ (∫ x, b x ∂μ) < r + 1 / ((n : ℝ) + 1) := by
    have hc : upperLebesgueIntegral μ f < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [hu, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨u, h⟩ := iInf_lt_iff.mp hc
    exact ⟨u.val, u.property.1, u.property.2.1, u.property.2.2, EReal.coe_lt_coe_iff.mp h⟩
  choose a ha hia hal hva using hl'
  choose b hb hib hbu hvb using hu'
  have hf := integrable_of_squeezing_approximations hia hib ha hb hal hbu (by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    exact ⟨n, by linarith [hva n, hvb n]⟩)
  refine ⟨hf, le_antisymm ?_ ?_⟩
  · have hm : ((∫ x, f x ∂μ : ℝ) : EReal) ≤ upperLebesgueIntegral μ f :=
      le_iInf fun u => EReal.coe_le_coe_iff.mpr (integral_mono hf u.property.2.1 u.property.2.2)
    exact EReal.coe_le_coe_iff.mp (hm.trans_eq hu)
  · have hm : lowerLebesgueIntegral μ f ≤ ((∫ x, f x ∂μ : ℝ) : EReal) :=
      iSup_le fun l => EReal.coe_le_coe_iff.mpr (integral_mono l.property.2.1 hf l.property.2.2)
    exact EReal.coe_le_coe_iff.mp (hl.symm.le.trans hm)

end AnalysisII.Chapter19

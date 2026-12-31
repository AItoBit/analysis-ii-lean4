import Mathlib.Tactic.Ring
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.BoxIntegral.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology BigOperators BoxIntegral

namespace AnalysisII.Chapter14

/-- §14.2. Uniform convergence implies pointwise convergence on the same set. -/
theorem uniform_implies_pointwise {X Y : Type*} [MetricSpace Y] {s : Set X}
    {F : ℕ → X → Y} {f : X → Y} (h : TendstoUniformlyOn F f atTop s) {x : X} (hx : x ∈ s) :
    Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  h.tendsto_at hx

/-- §14.3. A uniform limit of continuous functions on a set is continuous there. -/
theorem continuous_uniform_limit {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {s : Set X} {F : ℕ → X → Y} {f : X → Y}
    (h : TendstoUniformlyOn F f atTop s) (hF : ∀ n, ContinuousOn (F n) s) :
    ContinuousOn f s :=
  h.continuousOn (Eventually.of_forall hF)

/-- §14.5. The Weierstrass M-test for normed spaces. -/
theorem weierstrass_m_test {X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {s : Set X} {F : ℕ → X → E} {bound : ℕ → ℝ} (hb : Summable bound)
    (hF : ∀ n x, x ∈ s → ‖F n x‖ ≤ bound n) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, F n x)
      (fun x => ∑' n, F n x) atTop s :=
  tendstoUniformlyOn_tsum_nat hb hF

/-- §14.8. The Weierstrass approximation theorem on a compact real interval. -/
theorem weierstrass_approximation (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x ∈ Icc a b, |p.eval x - f x| < ε :=
  exists_polynomial_near_of_continuousOn a b f hf ε hε

section Limits

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- §14.1 (Definition 14.1.1). The within-set limit does not omit the base point. -/
theorem tendsto_within_iff_epsilon_delta {s : Set X} {f : X → Y} {a : X} {L : Y} :
    Tendsto f (𝓝[s] a) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ s, dist x a < δ → dist (f x) L < ε :=
  Metric.tendsto_nhdsWithin_nhds

/-- §14.1 (Proposition 14.1.5(c)). The open-neighborhood criterion, including
the relative-domain condition. -/
theorem tendsto_within_iff_open_neighborhoods {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set A} {f : A → B} {a : A} {L : B} :
    Tendsto f (𝓝[s] a) (𝓝 L) ↔ ∀ V : Set B, IsOpen V → L ∈ V →
      ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ MapsTo f (U ∩ s) V := by
  constructor
  · intro h V hV hLV
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h (hV.mem_nhds hLV)) with ⟨W, hW, hm⟩
    obtain ⟨U, hUW, hUo, haU⟩ := mem_nhds_iff.mp hW
    exact ⟨U, hUo, haU, fun _ hx => hm ⟨hUW hx.1, hx.2⟩⟩
  · intro h V hV
    obtain ⟨W, hWV, hWo, hLW⟩ := mem_nhds_iff.mp hV
    obtain ⟨U, hUo, haU, hU⟩ := h W hWo hLW
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨U, hUo.mem_nhds haU, fun _ hx => hWV (hU hx)⟩

/-- §14.1 (Proposition 14.1.5(b)). Sequential test for a metric within-set limit. -/
theorem tendsto_within_iff_sequences {s : Set X} {f : X → Y} {a : X} {L : Y} :
    Tendsto f (𝓝[s] a) (𝓝 L) ↔ ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      Tendsto u atTop (𝓝 a) → Tendsto (f ∘ u) atTop (𝓝 L) := by
  constructor
  · intro h u hu ha
    exact h.comp (tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hu⟩)
  · intro h
    by_contra hn
    rw [tendsto_within_iff_epsilon_delta] at hn
    push_neg at hn
    obtain ⟨ε, hε, hfail⟩ := hn
    have hw (n : ℕ) : ∃ x ∈ s, dist x a < (1 : ℝ) / (n + 1) ∧ ε ≤ dist (f x) L :=
      hfail _ (one_div_pos.mpr (by positivity))
    choose u hu hdu hdf using hw
    have hrad : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def, Nat.cast_add, Nat.cast_one] using tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    have hlim : Tendsto u atTop (𝓝 a) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => (hdu n).le) hrad)
    have hlim' : Tendsto (fun n => dist (f (u n)) L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (h u hu hlim)
    have hh : ε ≤ (0 : ℝ) := ge_of_tendsto (x := (atTop : Filter ℕ)) hlim' (Eventually.of_forall hdf)
    exact (not_le_of_gt hε) hh

/-- §14.1 (Remarks 14.1.6 and 14.1.7). The adherent-point hypothesis gives a
nontrivial filter, which yields uniqueness of the limit. -/
theorem within_limit_unique {s : Set X} {f : X → Y} {a : X} {L M : Y} (ha : a ∈ closure s)
    (hL : Tendsto f (𝓝[s] a) (𝓝 L)) (hM : Tendsto f (𝓝[s] a) (𝓝 M)) : L = M := by
  letI : NeBot (𝓝[s] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  exact tendsto_nhds_unique hL hM

/-- §14.1 (Exercise 14.1.1). The unpunctured limit is the punctured limit
together with agreement at the base point. -/
theorem unpunctured_limit_iff {s : Set X} {f : X → Y} {a : X} {L : Y} (ha : a ∈ s) :
    Tendsto f (𝓝[s] a) (𝓝 L) ↔ f a = L ∧ Tendsto f (𝓝[s \ {a}] a) (𝓝 L) := by
  have hins : insert a (s \ {a}) = s := by
    ext x
    by_cases h : x = a
    · simp [h, ha]
    · simp [h]
  conv_lhs => rw [← hins, nhdsWithin_insert, tendsto_sup]
  constructor
  · rintro ⟨hp, ht⟩
    have hc : Tendsto f (pure a) (𝓝 (f a)) := tendsto_pure_nhds f a
    exact ⟨tendsto_nhds_unique hc hp, ht⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨tendsto_pure_nhds f a, ht⟩

/-- §14.1 (Exercise 14.1.5). Limits relative to a set compose through
the image of that set. -/
theorem within_limit_comp {s : Set X} {f : X → Y} {g : Y → Z} {a : X} {b : Y} {c : Z}
    (hf : Tendsto f (𝓝[s] a) (𝓝 b)) (hg : Tendsto g (𝓝[f '' s] b) (𝓝 c)) :
    Tendsto (g ∘ f) (𝓝[s] a) (𝓝 c) := by
  apply hg.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hf,
    (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[s] a, x ∈ s).mono fun x hx => mem_image_of_mem f hx⟩

/-- §14.1 (Exercise 14.1.6). Real limit laws for a relative metric domain. -/
theorem within_real_limit_laws {s : Set X} {a : X} {f g : X → ℝ} {L M : ℝ}
    (hf : Tendsto f (𝓝[s] a) (𝓝 L)) (hg : Tendsto g (𝓝[s] a) (𝓝 M)) :
    Tendsto (fun x => f x + g x) (𝓝[s] a) (𝓝 (L + M)) ∧
    Tendsto (fun x => f x - g x) (𝓝[s] a) (𝓝 (L - M)) ∧
    Tendsto (fun x => f x * g x) (𝓝[s] a) (𝓝 (L * M)) ∧
    (M ≠ 0 → Tendsto (fun x => f x / g x) (𝓝[s] a) (𝓝 (L / M))) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, fun h => hf.div hg h⟩

end Limits

section Uniform

variable {X Y : Type*} [MetricSpace Y]

/-- §14.2 (Definition 14.2.7). One index works for every point of the domain. -/
theorem uniform_convergence_iff_common_index {s : Set X} {F : ℕ → X → Y} {f : X → Y} :
    TendstoUniformlyOn F f atTop s ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ s, dist (F n x) (f x) < ε := by
  simp only [Metric.tendstoUniformlyOn_iff, eventually_atTop, dist_comm]

/-- §14.2 (Exercise 14.2.3). Continuous postcomposition preserves pointwise convergence. -/
theorem pointwise_limit_continuous_comp {s : Set X} {F : ℕ → X → Y} {f : X → Y} {g : Y → ℝ}
    (h : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (hg : Continuous g) :
    ∀ x ∈ s, Tendsto (fun n => g (F n x)) atTop (𝓝 (g (f x))) :=
  fun x hx => (hg.tendsto (f x)).comp (h x hx)

/-- §14.2. A uniform limit is unique at each point of the set. -/
theorem uniform_limit_eq_on {s : Set X} {F : ℕ → X → Y} {f g : X → Y}
    (hf : TendstoUniformlyOn F f atTop s) (hg : TendstoUniformlyOn F g atTop s) :
    EqOn f g s := fun _ hx => tendsto_nhds_unique (hf.tendsto_at hx) (hg.tendsto_at hx)

/-- §14.3 (Theorem 14.3.1). Uniform limits preserve continuity at a point. -/
theorem uniform_limit_continuousAt [TopologicalSpace X] {F : ℕ → X → Y} {f : X → Y} {x : X}
    (h : TendstoUniformly F f atTop) (hc : ∀ n, ContinuousAt (F n) x) :
    ContinuousAt f x :=
  h.tendsto_of_eventually_tendsto (Eventually.of_forall hc) (h.tendsto_at x)

/-- §14.3 (Corollary 14.3.2). Uniform limits of continuous functions remain continuous. -/
theorem uniform_limit_continuous [TopologicalSpace X] {F : ℕ → X → Y} {f : X → Y}
    (h : TendstoUniformly F f atTop) (hc : ∀ n, Continuous (F n)) : Continuous f :=
  h.continuous (Eventually.of_forall hc)

/-- §14.3 (Proposition 14.3.3). Limits of uniformly convergent functions
can be interchanged with the within-set limit at an adherent point. -/
theorem interchange_uniform_and_within_limit [MetricSpace X] [CompleteSpace Y]
    {s : Set X} {a : X} {F : ℕ → X → Y} {f : X → Y} {L : ℕ → Y}
    (ha : a ∈ closure s) (hu : TendstoUniformlyOn F f atTop s)
    (hL : ∀ n, Tendsto (F n) (𝓝[s] a) (𝓝 (L n))) :
    ∃ ℓ : Y, Tendsto L atTop (𝓝 ℓ) ∧ Tendsto f (𝓝[s] a) (𝓝 ℓ) := by
  letI : NeBot (𝓝[s] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hC : CauchySeq L := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (L m) (L n) ≤ ε / 2 := le_of_tendsto ((hL m).dist (hL n))
      ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[s] a, x ∈ s).mono fun x hx => (hN m hm n hn x hx).le)
    exact hdist.trans_lt (half_lt_self hε)
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hC
  have hFilter : TendstoUniformlyOnFilter F f atTop (𝓝[s] a) :=
    (tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mp hu).mono_right inf_le_right
  exact ⟨ℓ, hℓ, hFilter.tendsto_of_eventually_tendsto (Eventually.of_forall hL) hℓ⟩

/-- §14.3 (Proposition 14.3.4). Uniform approximation controls evaluation at
a moving argument. -/
theorem uniform_limit_moving_argument [TopologicalSpace X] {F : ℕ → X → Y} {f : X → Y}
    {u : ℕ → X} {x : X} (h : TendstoUniformly F f atTop)
    (hc : ∀ n, Continuous (F n)) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 (f x)) :=
  h.tendsto_comp (uniform_limit_continuous h hc).continuousAt hu

/-- §14.3 (Proposition 14.3.6). One bounded approximant within a uniform
distance is enough to bound the limiting function. -/
theorem uniform_limit_bounded {F : ℕ → X → Y} {f : X → Y} (h : TendstoUniformly F f atTop)
    (hB : ∀ n, Bornology.IsBounded (range (F n))) : Bornology.IsBounded (range f) := by
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp h 1 zero_lt_one).exists
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (hB n)
  refine Metric.isBounded_range_iff.mpr ⟨C + 2, fun x y => ?_⟩
  have hx := hn x
  have hy : dist (F n y) (f y) < 1 := by rw [dist_comm]; exact hn y
  have hxy := hC x y
  have ht := dist_triangle (f x) (F n x) (f y)
  have ht' := dist_triangle (F n x) (F n y) (f y)
  linarith

/-- §14.4 (Proposition 14.4.4). On bounded continuous functions the
supremum metric induces uniform convergence. -/
theorem bounded_continuous_sup_metric [TopologicalSpace X] {F : ℕ → BoundedContinuousFunction X Y} {f : BoundedContinuousFunction X Y} :
    Tendsto F atTop (𝓝 f) ↔ TendstoUniformly (fun n x => F n x) f atTop :=
  BoundedContinuousFunction.tendsto_iff_tendstoUniformly

/-- §14.4 (Theorem 14.4.5). Completeness of bounded continuous maps. -/
theorem bounded_continuous_complete [TopologicalSpace X] [CompleteSpace Y] :
    CompleteSpace (BoundedContinuousFunction X Y) := inferInstance

/-- §14.4 (Exercise 14.4.4). On the function space with product topology,
sequence convergence is exactly pointwise convergence. -/
theorem function_space_pointwise_iff {F : ℕ → X → Y} {f : X → Y} :
    Tendsto F atTop (𝓝 f) ↔ ∀ x : X, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  tendsto_pi_nhds

/-- §14.4. A uniformly Cauchy sequence of arbitrary functions into a
complete metric space converges uniformly on the same set. -/
theorem uniform_cauchy_has_uniform_limit [CompleteSpace Y] {s : Set X} {F : ℕ → X → Y}
    (h : UniformCauchySeqOn F atTop s) : ∃ f : X → Y, TendstoUniformlyOn F f atTop s := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hl (x : s) : ∃ y : Y, Tendsto (fun n => F n x) atTop (𝓝 y) :=
      cauchySeq_tendsto_of_complete (h.cauchy_map x.property)
    choose g hg using hl
    let f (x : X) := if hx : x ∈ s then g ⟨x, hx⟩ else F 0 x₀
    refine ⟨f, h.tendstoUniformlyOn_of_tendsto fun x hx => ?_⟩
    simpa only [f, dif_pos hx] using hg ⟨x, hx⟩
  · haveI : IsEmpty X := not_nonempty_iff.mp hX
    refine ⟨isEmptyElim, ?_⟩
    rw [Set.eq_empty_of_isEmpty s]
    exact tendstoUniformlyOn_empty

end Uniform

/-- §14.5 (Exercise 14.5.1). The triangle inequality for the supremum norm
of a finite sum of bounded continuous maps. -/
theorem supremum_norm_sum_le {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → BoundedContinuousFunction X ℝ) :
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ :=
  norm_sum_le s f

/-- §14.5 (Theorem 14.5.7). Under the M-test bound the sum is continuous
on any set where the individual terms are continuous. -/
theorem weierstrass_m_test_continuous {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] {s : Set X} {F : ℕ → X → E} {bound : ℕ → ℝ}
    (hb : Summable bound) (hF : ∀ n x, x ∈ s → ‖F n x‖ ≤ bound n)
    (hc : ∀ n, ContinuousOn (F n) s) :
    ContinuousOn (fun x => ∑' n, F n x) s :=
  continuous_uniform_limit (weierstrass_m_test hb hF)
    (fun _ => continuousOn_finset_sum _ (fun i _ => hc i))

/-- §14.6. Bochner/interval integration commutes with uniform convergence
on an interval for continuous approximants. -/
theorem interval_integral_uniform_limit {a b : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hu : TendstoUniformlyOn F f atTop (uIcc a b))
    (hF : ∀ n, ContinuousOn (F n) (uIcc a b)) :
    IntervalIntegrable f MeasureTheory.volume a b ∧
    Tendsto (fun n => ∫ x in a..b, F n x) atTop (𝓝 (∫ x in a..b, f x)) := by
  have hf := continuous_uniform_limit hu hF
  have hfi : IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable
  refine ⟨hfi, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  let δ := ε / (|b - a| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨N, hN⟩ := uniform_convergence_iff_common_index.mp hu δ hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hF n).intervalIntegrable hfi]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => F n x - f x) (a := a) (b := b) (C := δ) fun x hx => by
      rw [← dist_eq_norm]
      exact (hN n hn x (uIoc_subset_uIcc hx)).le
  have hmul : δ * (|b - a| + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact hbound.trans_lt (by linarith)

/-- §14.7 (Theorem 14.7.1, derivative identification). On an open set,
a pointwise limit has the uniform limit of the derivatives as its derivative. -/
theorem derivative_of_pointwise_limit_of_uniform_derivatives {s : Set ℝ} {F D : ℕ → ℝ → ℝ}
    {f d : ℝ → ℝ} (hs : IsOpen s) (hd : TendstoUniformlyOn D d atTop s)
    (hF : ∀ n x, x ∈ s → HasDerivAt (F n) (D n x) x)
    (h : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (d x) x :=
  hasDerivAt_of_tendstoUniformlyOn hs hd (Eventually.of_forall hF) h hx

/-- §14.8 (Corollaries 14.8.15, 14.8.18 and 14.8.19). Approximation on
the unit interval follows for any continuous function there. -/
theorem weierstrass_unit_interval (f : C(Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ x : Icc (0 : ℝ) 1, |p.eval (x : ℝ) - f x| < ε :=
  by
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε hε
    exact ⟨p, (ContinuousMap.norm_lt_iff _ hε).mp hp⟩

open BoxIntegral

private noncomputable def boxVolume {ι : Type*} [Fintype ι] (I : Box ι) : ℝ :=
  (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).toBoxAdditive I

private theorem boxVolume_nonneg {ι : Type*} [Fintype ι] (I : Box ι) :
    0 ≤ boxVolume I := ENNReal.toReal_nonneg

private theorem tagged_sum_uniform_bound {ι : Type*} [Fintype ι] {I : Box ι}
    {f g : (ι → ℝ) → ℝ} {C : ℝ} {π : TaggedPrepartition I} (hπ : π.IsPartition)
    (h : ∀ x ∈ I.Icc, |f x - g x| ≤ C) :
    dist (integralSum f BoxAdditiveMap.volume π) (integralSum g BoxAdditiveMap.volume π) ≤
      boxVolume I * C := by
  let V := (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).toBoxAdditive
  have hsum : ∑ J ∈ π.boxes, boxVolume J = boxVolume I :=
    V.sum_partition_boxes le_top hπ
  simp only [Real.dist_eq, integralSum, BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    |∑ J ∈ π.boxes, boxVolume J * (f (π.tag J) - g (π.tag J))|
        ≤ ∑ J ∈ π.boxes, |boxVolume J * (f (π.tag J) - g (π.tag J))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J ∈ π.boxes, boxVolume J * C := by
      exact Finset.sum_le_sum fun J _ => by
        rw [abs_mul, abs_of_nonneg (boxVolume_nonneg J)]
        exact mul_le_mul_of_nonneg_left (h _ (π.tag_mem_Icc J)) (boxVolume_nonneg J)
    _ = boxVolume I * C := by rw [← Finset.sum_mul, hsum]

/-- §14.6 (Theorem 14.6.1). Riemann integrability
and the value of the integral are preserved by uniform convergence on a box. -/
theorem riemann_integrable_uniform_limit {ι : Type*} [Fintype ι] (I : Box ι)
    {F : ℕ → (ι → ℝ) → ℝ} {f : (ι → ℝ) → ℝ}
    (hu : TendstoUniformlyOn F f atTop I.Icc)
    (hF : ∀ n, Integrable I IntegrationParams.Riemann (F n) BoxAdditiveMap.volume) :
    Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume ∧
    Tendsto (fun n => integral I IntegrationParams.Riemann (F n) BoxAdditiveMap.volume) atTop
      (𝓝 (integral I IntegrationParams.Riemann f BoxAdditiveMap.volume)) := by
  have hV := boxVolume_nonneg I
  have hfi : Integrable I IntegrationParams.Riemann f BoxAdditiveMap.volume := by
    refine integrable_iff_cauchy_basis.mpr fun ε hε => ?_
    let C := (ε / 4) / (boxVolume I + 1)
    have hC : 0 < C := div_pos (by linarith) (by linarith)
    have hsmall : boxVolume I * C ≤ ε / 4 := by
      have hh : C * (boxVolume I + 1) = ε / 4 := div_mul_cancel₀ _ (by linarith)
      linarith
    obtain ⟨N, hN⟩ := uniform_convergence_iff_common_index.mp hu C hC
    obtain ⟨r, hr, hpart⟩ := integrable_iff_cauchy_basis.mp (hF N) (ε / 2) (half_pos hε)
    refine ⟨r, hr, fun c₁ c₂ π₁ π₂ h₁ hp₁ h₂ hp₂ => ?_⟩
    have hb (π : TaggedPrepartition I) (hp : π.IsPartition) :
        dist (integralSum (F N) BoxAdditiveMap.volume π) (integralSum f BoxAdditiveMap.volume π) ≤
          ε / 4 :=
      (tagged_sum_uniform_bound hp fun x hx => by
        rw [← Real.dist_eq]
        exact (hN N le_rfl x hx).le).trans hsmall
    have hd := hpart c₁ c₂ π₁ π₂ h₁ hp₁ h₂ hp₂
    exact (dist_triangle4 _ _ _ _).trans (by
      have hh₁ := hb π₁ hp₁
      rw [dist_comm] at hh₁
      linarith [hb π₂ hp₂])
  refine ⟨hfi, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  let C := ε / (boxVolume I + 1)
  have hC : 0 < C := div_pos hε (by linarith)
  have hsmall : boxVolume I * C < ε := by
    have hh : C * (boxVolume I + 1) = ε := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨N, hN⟩ := uniform_convergence_iff_common_index.mp hu C hC
  refine ⟨N, fun n hn => ?_⟩
  refine (le_of_tendsto ((hF n).hasIntegral.tendsto.dist hfi.hasIntegral.tendsto) ?_).trans_lt hsmall
  exact (IntegrationParams.eventually_isPartition _ I).mono fun _π hp =>
    tagged_sum_uniform_bound hp fun x hx => by
      rw [← Real.dist_eq]
      exact (hN n hn x hx).le


/-- Proposition 14.1.5(d): extend the restriction to the punctured set at the base point.
For the unpunctured limit, the original value must agree whenever it was already defined. -/
theorem within_limit_iff_continuous_extension {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {s : Set X} {f : X → Y} {a : X} {L : Y} [DecidableEq X] :
    Tendsto f (𝓝[s] a) (𝓝 L) ↔
      (a ∈ s → f a = L) ∧ ContinuousWithinAt (fun x => if x = a then L else f x) (insert a s) a := by
  let g : X → Y := fun x => if x = a then L else f x
  have hga : g a = L := if_pos rfl
  have hgf : ∀ x ∈ s \ {a}, g x = f x := fun x hx => if_neg hx.2
  have hset : insert a s \ {a} = s \ {a} := by
    ext x
    simp only [mem_diff, mem_insert_iff, mem_singleton_iff]
    tauto
  have hcontinuous : ContinuousWithinAt g (insert a s) a ↔
      Tendsto f (𝓝[s \ {a}] a) (𝓝 L) := by
    rw [ContinuousWithinAt, hga, unpunctured_limit_iff (mem_insert a s), hset, and_iff_right hga]
    exact ⟨fun h => h.congr' (eventually_nhdsWithin_of_forall hgf),
      fun h => h.congr' (eventually_nhdsWithin_of_forall fun x hx => (hgf x hx).symm)⟩
  change _ ↔ (a ∈ s → f a = L) ∧ ContinuousWithinAt g (insert a s) a
  rw [hcontinuous]
  by_cases ha : a ∈ s
  · rw [unpunctured_limit_iff ha]
    simp [ha]
  · have hs : s \ {a} = s := by
      ext x
      simp only [mem_diff, mem_singleton_iff]
      exact ⟨And.left, fun hx => ⟨hx, fun he => ha (he ▸ hx)⟩⟩
    simp [hs, ha]

/-- Example 14.2.3: pointwise convergence of the scaled identity on the real line. -/
theorem scaled_identity_pointwise_zero (x : ℝ) :
    Tendsto (fun n : ℕ => x / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul x

/-- Example 14.2.9: on the unit interval the scaled identity converges uniformly. -/
theorem scaled_identity_uniform_zero :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x / (n : ℝ)) (fun _ => 0) atTop (Icc 0 1) := by
  rw [uniform_convergence_iff_common_index]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (scaled_identity_pointwise_zero 1) ε hε
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hx.1 (Nat.cast_nonneg n))]
  have hbound := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg n))] at hbound
  exact (div_le_div_of_nonneg_right hx.2 (Nat.cast_nonneg n)).trans_lt hbound

/-- Example 14.2.4: pointwise convergence of the powers on the closed unit interval. -/
theorem unit_interval_powers_pointwise (x : ℝ) (hx : x ∈ Icc 0 1) :
    Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 (if x = 1 then 1 else 0)) := by
  by_cases he : x = 1
  · subst x
    simp
  · simpa only [if_neg he] using tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 (lt_of_le_of_ne hx.2 he)

/-- Example 14.2.5: the limits of the powers at the endpoint differ from the
within-set limit of their pointwise limit. -/
theorem unit_interval_powers_iterated_limits :
    (∀ n : ℕ, Tendsto (fun x : ℝ => x ^ n) (𝓝[Ico 0 1] 1) (𝓝 1)) ∧
      Tendsto (fun x : ℝ => if x = 1 then (1 : ℝ) else 0) (𝓝[Ico 0 1] 1) (𝓝 0) := by
  constructor
  · intro n
    simpa only [ContinuousWithinAt, one_pow] using (continuous_pow n).continuousWithinAt (s := Ico (0 : ℝ) 1) (x := 1)
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (if_neg hx.2.ne).symm)

/-- Example 14.2.4 and Exercise 14.2.2: the endpoint jump prevents uniform convergence. -/
theorem unit_interval_powers_not_uniform :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n)
      (fun x => if x = 1 then 1 else 0) atTop (Icc 0 1) := by
  intro hu
  have hc := hu.continuousOn (Eventually.of_forall fun n => (continuous_pow n).continuousOn)
  have ht := (hc 1 (by norm_num : (1 : ℝ) ∈ Icc 0 1)).mono
    (show Ico (0 : ℝ) 1 ⊆ Icc 0 1 from fun _ hx => ⟨hx.1, hx.2.le⟩)
  have hlim : Tendsto (fun x : ℝ => if x = 1 then (1 : ℝ) else 0) (𝓝[Ico 0 1] 1) (𝓝 1) := by
    simpa only [ContinuousWithinAt, if_pos (show (1 : ℝ) = 1 from rfl)] using ht
  have ha : (1 : ℝ) ∈ closure (Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  have he := within_limit_unique ha hlim unit_interval_powers_iterated_limits.2
  exact one_ne_zero he


/-- Exercise 14.3.8. Products converge uniformly when both sequences are
uniformly bounded and converge uniformly. -/
theorem uniformly_bounded_products {X : Type*} {s : Set X}
    {F G : ℕ → X → ℝ} {f g : X → ℝ} {M : ℝ} (hM : 0 < M)
    (hF : TendstoUniformlyOn F f atTop s) (hG : TendstoUniformlyOn G g atTop s)
    (hbound : ∀ n x, x ∈ s → |F n x| ≤ M ∧ |G n x| ≤ M) :
    TendstoUniformlyOn (fun n x => F n x * G n x) (fun x => f x * g x) atTop s := by
  have hg (x : X) (hx : x ∈ s) : |g x| ≤ M :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hG.tendsto_at hx))
      (Eventually.of_forall fun n => (hbound n x hx).2)
  rw [uniform_convergence_iff_common_index]
  intro ε hε
  let δ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hM)
  obtain ⟨N, hN⟩ := uniform_convergence_iff_common_index.mp hF δ hδ
  obtain ⟨P, hP⟩ := uniform_convergence_iff_common_index.mp hG δ hδ
  refine ⟨max N P, fun n hn x hx => ?_⟩
  have hfn := hN n ((le_max_left N P).trans hn) x hx
  have hgn := hP n ((le_max_right N P).trans hn) x hx
  rw [Real.dist_eq] at hfn hgn ⊢
  calc
    |F n x * G n x - f x * g x| =
        |F n x * (G n x - g x) + (F n x - f x) * g x| := by
      congr 1
      ring
    _ ≤ |F n x * (G n x - g x)| + |(F n x - f x) * g x| := abs_add_le _ _
    _ ≤ M * |G n x - g x| + |F n x - f x| * M := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (hbound n x hx).1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg _))
    _ < M * δ + δ * M :=
      add_lt_add (mul_lt_mul_of_pos_left hgn hM) (mul_lt_mul_of_pos_right hfn hM)
    _ = ε := by
      rw [show M * δ + δ * M = δ * (2 * M) by ring]
      exact div_mul_cancel₀ _ (mul_pos two_pos hM).ne'


/-- Corollary 14.6.2 and Exercise 14.6.1. A uniformly convergent series of
Riemann-integrable terms can be integrated term by term. The sums on the
integral side are taken in natural index order. -/
theorem riemann_integral_uniform_series {ι : Type*} [Fintype ι] (I : BoxIntegral.Box ι)
    {F : ℕ → (ι → ℝ) → ℝ} {f : (ι → ℝ) → ℝ}
    (hu : TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, F n x) f atTop I.Icc)
    (hF : ∀ n, BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
      (F n) BoxIntegral.BoxAdditiveMap.volume) :
    BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann f BoxIntegral.BoxAdditiveMap.volume ∧
    Tendsto (fun N => ∑ n ∈ Finset.range N,
      BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann (F n) BoxIntegral.BoxAdditiveMap.volume)
      atTop (𝓝 (BoxIntegral.integral I BoxIntegral.IntegrationParams.Riemann f
        BoxIntegral.BoxAdditiveMap.volume)) := by
  have hh (N : ℕ) := BoxIntegral.HasIntegral.sum (s := Finset.range N)
    (fun n _ => (hF n).hasIntegral)
  obtain ⟨hi, ht⟩ := riemann_integrable_uniform_limit I hu (fun N => (hh N).integrable)
  exact ⟨hi, ht.congr fun N => (hh N).integral_eq⟩

/-- Exercise 14.2.1(a). Small translations recover continuity from the
pointwise limits of every sequence of translations. -/
theorem continuous_iff_translations_pointwise {Y : Type*} [MetricSpace Y] {f : ℝ → Y} :
    Continuous f ↔ ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
      ∀ x, Tendsto (fun n => f (x - u n)) atTop (𝓝 (f x)) := by
  constructor
  · intro hf u hu x
    exact (hf.tendsto x).comp (by simpa only [sub_zero] using tendsto_const_nhds.sub hu)
  · intro h
    apply continuous_iff_seqContinuous.mpr
    intro u x hu
    have hz : Tendsto (fun n => x - u n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := x)).sub hu
    simpa only [sub_sub_cancel] using h _ hz x

/-- Exercise 14.2.1(b). Small translations recover uniform continuity
from the uniform limits of every sequence of translations. -/
theorem uniformContinuous_iff_translations_uniform {Y : Type*} [MetricSpace Y] {f : ℝ → Y} :
    UniformContinuous f ↔ ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) →
      TendstoUniformly (fun n x => f (x - u n)) f atTop := by
  constructor
  · intro h u hu
    rw [← tendstoUniformlyOn_univ, uniform_convergence_iff_common_index]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp h ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu δ hδ
    refine ⟨N, fun n hn x _ => hd ?_⟩
    simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg, sub_zero] using hN n hn
  · intro h
    by_contra hn
    rw [Metric.uniformContinuous_iff] at hn
    push_neg at hn
    obtain ⟨ε, hε, hbad⟩ := hn
    have hw (n : ℕ) : ∃ a b : ℝ, dist a b < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f a) (f b) :=
      hbad _ (by positivity)
    choose a b hab hbad' using hw
    have hrad := tendsto_one_div_add_atTop_nhds_zero_nat
    have hu : Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hrad
      simpa only [Real.dist_eq, sub_zero, abs_sub_comm] using (hab n).le
    obtain ⟨N, hN⟩ := uniform_convergence_iff_common_index.mp
      (tendstoUniformlyOn_univ.mpr (h _ hu)) ε hε
    have hi := hN N le_rfl (b N) (Set.mem_univ _)
    rw [sub_sub_cancel] at hi
    exact (not_lt_of_ge (hbad' N)) hi

end AnalysisII.Chapter14

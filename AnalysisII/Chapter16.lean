import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle

open Filter MeasureTheory Set
open scoped BigOperators Topology InnerProductSpace Convolution ENNReal

namespace AnalysisII.Chapter16

variable {T : ℝ}

/-- §16.3. Multiplication of Fourier monomials adds their integer frequencies. -/
theorem fourier_monomial_mul (m n : ℤ) (x : AddCircle T) :
    fourier (m + n) x = fourier m x * fourier n x :=
  fourier_add

/-- §16.5. Fourier inversion in the Hilbert space on the circle. -/
theorem fourier_inversion_l2 [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourierLp 2 n) f :=
  hasSum_fourier_series_L2 f

/-- §16.5. Parseval's identity with normalized Haar measure. -/
theorem parseval [Fact (0 < T)]
    (f : Lp ℂ 2 (@AddCircle.haarAddCircle T _)) :
    ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 =
      ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

/-- §16.5. Summable Fourier coefficients yield pointwise inversion for continuous functions. -/
theorem fourier_inversion_pointwise [Fact (0 < T)]
    (f : ContinuousMap (AddCircle T) ℂ) (hf : Summable (fourierCoeff f)) (x : AddCircle T) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourier n x) (f x) :=
  has_pointwise_sum_fourier_series_of_summable hf x


/-- §16.1.1. A continuous map on the circle lifts to a periodic continuous map on the line. -/
theorem continuous_periodic_lift (f : C(AddCircle T, ℂ)) :
    Continuous (fun x : ℝ => f (x : AddCircle T)) ∧
      Function.Periodic (fun x : ℝ => f (x : AddCircle T)) T := by
  refine ⟨f.continuous.comp continuous_quotient_mk', ?_⟩
  intro x
  exact congrArg f (AddCircle.coe_add_period T x)

/-- §16.1.5(a). A continuous periodic function is bounded by its supremum norm. -/
theorem circle_function_bounded [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (x : AddCircle T) :
    ‖f x‖ ≤ ‖f‖ :=
  ContinuousMap.norm_coe_le_norm f x

/-- §16.1.5(c). The uniform limit of continuous functions on the circle is continuous. -/
theorem circle_uniform_limit {F : ℕ → C(AddCircle T, ℂ)} {f : AddCircle T → ℂ}
    (h : TendstoUniformly (fun n => (F n : AddCircle T → ℂ)) f atTop) : Continuous f :=
  h.continuous (Eventually.of_forall fun n => (F n).continuous)

/-- Exercise 16.1.3. Continuous functions on the compact circle are complete in the sup norm. -/
theorem circle_sup_complete [Fact (0 < T)] : CompleteSpace C(AddCircle T, ℂ) :=
  inferInstance

/-- §16.2.1. The inner product in the book is linear in its first input. -/
noncomputable def circleInner [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) : ℂ :=
  ∫ x : AddCircle T, f x * star (g x) ∂AddCircle.haarAddCircle

/-- §16.2.1. Continuous functions embed canonically in the normalized Haar L² space. -/
noncomputable def circleToL2 [Fact (0 < T)] (f : C(AddCircle T, ℂ)) :
    Lp ℂ 2 (@AddCircle.haarAddCircle T _) :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f

theorem circleInner_eq_L2_inner [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    circleInner f g = ⟪circleToL2 g, circleToL2 f⟫_ℂ := by
  rw [circleInner, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f,
    ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle g] with x hf hg
  rw [show (circleToL2 f : AddCircle T → ℂ) x = f x from hf,
    show (circleToL2 g : AddCircle T → ℂ) x = g x from hg,
    RCLike.inner_apply', mul_comm]
  rfl

/-- §16.2.5(a). Conjugate symmetry for the book's convention. -/
theorem circleInner_conj_symm [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    star (circleInner f g) = circleInner g f := by
  rw [circleInner_eq_L2_inner, circleInner_eq_L2_inner]
  exact inner_conj_symm _ _

/-- §16.2.7(b). The Cauchy–Schwarz inequality for continuous functions in Haar L². -/
theorem circleInner_cauchy_schwarz [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    ‖circleInner f g‖ ≤ ‖circleToL2 f‖ * ‖circleToL2 g‖ := by
  rw [circleInner_eq_L2_inner, mul_comm]
  exact norm_inner_le_norm _ _

/-- Exercise 16.2.3. Normalized Haar mass is one, so the L² norm is bounded by
the supremum norm. -/
theorem circle_l2_norm_le_sup_norm [Fact (0 < T)] (f : C(AddCircle T, ℂ)) :
    ‖circleToL2 f‖ ≤ ‖f‖ := by
  have h := ContinuousMap.toLp_norm_le (p := (2 : ℝ≥0∞))
    (μ := AddCircle.haarAddCircle (T := T)) (𝕜 := ℂ) (E := ℂ)
  have hnorm : ‖(ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ)‖ ≤ 1 := by
    simpa [measureUnivNNReal, measure_univ] using h
  exact ((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ).le_opNorm f).trans <|
    by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)

/-- §16.3.1. The expression for a character on real representatives. -/
theorem character_exp (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle T) = Complex.exp (2 * Real.pi * Complex.I * n * x / T) :=
  fourier_coe_apply

/-- §16.3.2 and Exercise 16.3.1. The trigonometric polynomials form a star subalgebra. -/
theorem trigonometric_polynomials_span :
    (fourierSubalgebra (T := T)).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (@fourier T)) :=
  fourierSubalgebra_coe

theorem trigonometric_polynomials_mul (f g : C(AddCircle T, ℂ))
    (hf : f ∈ (fourierSubalgebra (T := T))) (hg : g ∈ (fourierSubalgebra (T := T))) :
    f * g ∈ (fourierSubalgebra (T := T)) :=
  mul_mem hf hg

/-- §16.3.5 and Exercise 16.3.2. The characters are orthonormal in normalized Haar L². -/
theorem characters_orthonormal [Fact (0 < T)] :
    Orthonormal ℂ (fourierLp (T := T) 2) :=
  orthonormal_fourier

/-- §16.3.7. Fourier coefficients computed over any lifted interval of length T. -/
theorem circle_coefficient_interval [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (n : ℤ) (a : ℝ) :
    fourierCoeff f n =
      (1 / T) • ∫ x in a..a + T, @fourier T (-n) x • f (x : AddCircle T) :=
  fourierCoeff_eq_intervalIntegral f n a

/-- §16.4.1. The trigonometric span is dense in the sup norm. -/
theorem trigonometric_polynomials_dense [Fact (0 < T)] :
    (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure = ⊤ :=
  span_fourier_closure_eq_top

/-- §16.4.2. Periodic convolution with respect to normalized Haar measure. -/
noncomputable def periodicConvolution [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    AddCircle T → ℂ :=
  convolution f g (ContinuousLinearMap.mul ℂ ℂ) AddCircle.haarAddCircle

theorem periodicConvolution_apply [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) (x : AddCircle T) :
    periodicConvolution f g x =
      ∫ y : AddCircle T, f y * g (x - y) ∂AddCircle.haarAddCircle :=
  rfl

/-- §16.4.4(a). The convolution of continuous periodic functions is continuous. -/
theorem periodicConvolution_continuous [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    Continuous (periodicConvolution f g) :=
  (HasCompactSupport.of_compactSpace _).continuous_convolution_right _
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).locallyIntegrable g.continuous

/-- §16.4.4(b). Haar invariance gives commutativity of periodic convolution. -/
theorem periodicConvolution_comm [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    periodicConvolution f g = periodicConvolution g f := by
  funext x
  change convolution f g (ContinuousLinearMap.mul ℂ ℂ) AddCircle.haarAddCircle x = _
  rw [convolution_mul_swap, periodicConvolution_apply]
  congr 1
  funext y
  exact mul_comm _ _

/-- The symmetric integer windows are cofinal in the finite subsets of ℤ. -/
theorem tendsto_symmetric_windows :
    Tendsto (fun n : ℕ => Finset.Icc (-(n : ℤ)) n) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  let N := s.sup Int.natAbs
  refine eventually_atTop.2 ⟨N, fun n hn i hi => ?_⟩
  have h : i.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hi).trans hn
  rw [Finset.mem_Icc]
  omega

/-- §16.5.1. The symmetric Fourier partial sums converge in L². -/
theorem symmetric_fourier_convergence_l2 [Fact (0 < T)] (f : C(AddCircle T, ℂ)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.Icc (-(n : ℤ)) n,
      fourierCoeff f i • fourierLp 2 i) atTop (𝓝 (circleToL2 f)) := by
  simpa only [Function.comp_def, circleToL2, fourierCoeff_toLp] using
    (hasSum_fourier_series_L2 (circleToL2 f)).comp tendsto_symmetric_windows

/-- §16.5.3. Absolute summability implies uniform convergence of the symmetric Fourier sums. -/
theorem symmetric_fourier_convergence_uniform [Fact (0 < T)] (f : C(AddCircle T, ℂ))
    (hf : Summable (fourierCoeff f)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.Icc (-(n : ℤ)) n, fourierCoeff f i • fourier i)
      atTop (𝓝 f) :=
  (hasSum_fourier_series_of_summable hf).comp tendsto_symmetric_windows

/-- §16.5.4. Parseval for a continuous circle function, with the original integrand. -/
theorem circle_parseval [Fact (0 < T)] (f : C(AddCircle T, ℂ)) :
    ∑' i : ℤ, ‖fourierCoeff f i‖ ^ 2 =
      ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle := by
  calc
    _ = ∑' i : ℤ, ‖fourierCoeff (circleToL2 f) i‖ ^ 2 := by
      simp only [circleToL2, fourierCoeff_toLp]
    _ = ∫ x : AddCircle T, ‖(circleToL2 f : AddCircle T → ℂ) x‖ ^ 2
        ∂AddCircle.haarAddCircle := tsum_sq_fourierCoeff (circleToL2 f)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f] with x hx
      rw [show (circleToL2 f : AddCircle T → ℂ) x = f x from hx]


/-- Exercise 16.1.1. There is a unique representative in the half-open unit interval. -/
theorem integer_fractional_decomposition (x : ℝ) :
    ∃! p : ℤ × ℝ, p.2 ∈ Ico (0 : ℝ) 1 ∧ x = (p.1 : ℝ) + p.2 := by
  refine ⟨(⌊x⌋, Int.fract x), ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩, ?_⟩
  · change x = (⌊x⌋ : ℝ) + (x - ⌊x⌋)
    ring
  · rintro ⟨k, y⟩ ⟨hy, hxy⟩
    have hk : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [Prod.mk.injEq]
    exact ⟨hk.symm, by rw [Int.fract, hk]; linarith⟩

/-- §16.2.5(b). The book's inner product is positive definite. -/
theorem circleInner_self_eq_zero [Fact (0 < T)] (f : C(AddCircle T, ℂ)) :
    circleInner f f = 0 ↔ f = 0 := by
  rw [circleInner_eq_L2_inner, inner_self_eq_zero]
  change ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f = 0 ↔ _
  rw [← map_zero (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ)]
  exact (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle).eq_iff

/-- §16.2.5(c,d). The book's inner product is additive in either argument. -/
theorem circleInner_add_left [Fact (0 < T)] (f g h : C(AddCircle T, ℂ)) :
    circleInner (f + g) h = circleInner f h + circleInner g h := by
  simp only [circleInner_eq_L2_inner, circleToL2, map_add, inner_add_right]

theorem circleInner_add_right [Fact (0 < T)] (f g h : C(AddCircle T, ℂ)) :
    circleInner f (g + h) = circleInner f g + circleInner f h := by
  simp only [circleInner_eq_L2_inner, circleToL2, map_add, inner_add_left]

/-- §16.2.5(c,d). The book's inner product is linear first and conjugate linear second. -/
theorem circleInner_smul_left [Fact (0 < T)] (a : ℂ) (f g : C(AddCircle T, ℂ)) :
    circleInner (a • f) g = a * circleInner f g := by
  simp only [circleInner_eq_L2_inner, circleToL2, map_smul, inner_smul_right]

theorem circleInner_smul_right [Fact (0 < T)] (a : ℂ) (f g : C(AddCircle T, ℂ)) :
    circleInner f (a • g) = star a * circleInner f g := by
  simp only [circleInner_eq_L2_inner, circleToL2, map_smul, inner_smul_left, Complex.star_def]

/-- §16.2.7(d). The Pythagorean identity in normalized Haar L². -/
theorem circle_l2_pythagoras [Fact (0 < T)] (f g : C(AddCircle T, ℂ))
    (h : circleInner f g = 0) :
    ‖circleToL2 (f + g)‖ ^ 2 = ‖circleToL2 f‖ ^ 2 + ‖circleToL2 g‖ ^ 2 := by
  have h' : ⟪circleToL2 f, circleToL2 g⟫_ℂ = 0 := by
    rw [← circleInner_eq_L2_inner, ← circleInner_conj_symm, h, star_zero]
  have hsum : circleToL2 (f + g) = circleToL2 f + circleToL2 g :=
    map_add (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ) f g
  rw [hsum]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h'

/-- §16.3.6. An orthonormal character extracts its coefficient from a finite sum. -/
theorem finite_fourier_coefficient [Fact (0 < T)] (a : ℤ → ℂ) (s : Finset ℤ)
    {k : ℤ} (hk : k ∈ s) :
    ⟪fourierLp (T := T) 2 k, ∑ j ∈ s, a j • fourierLp (T := T) 2 j⟫_ℂ = a k :=
  (characters_orthonormal (T := T)).inner_right_sum a hk

private theorem circleIntegrable [Fact (0 < T)] {h : AddCircle T → ℂ} (hc : Continuous h) :
    Integrable h (AddCircle.haarAddCircle (T := T)) :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- §16.4.4(c) and Exercise 16.4.2. Additivity of periodic convolution in its second argument. -/
theorem periodicConvolution_add_right [Fact (0 < T)] (f g h : C(AddCircle T, ℂ)) :
    periodicConvolution f (g + h) = periodicConvolution f g + periodicConvolution f h := by
  funext x
  simp only [Pi.add_apply, periodicConvolution_apply, ContinuousMap.add_apply, mul_add]
  exact integral_add
    (circleIntegrable (f.continuous.mul (g.continuous.comp (continuous_const.sub continuous_id))))
    (circleIntegrable (f.continuous.mul (h.continuous.comp (continuous_const.sub continuous_id))))

theorem periodicConvolution_add_left [Fact (0 < T)] (f g h : C(AddCircle T, ℂ)) :
    periodicConvolution (f + g) h = periodicConvolution f h + periodicConvolution g h := by
  rw [periodicConvolution_comm (f + g) h, periodicConvolution_add_right,
    periodicConvolution_comm h f, periodicConvolution_comm h g]

/-- §16.4.4(c). Scalar homogeneity of periodic convolution. -/
theorem periodicConvolution_smul_left [Fact (0 < T)] (a : ℂ) (f g : C(AddCircle T, ℂ)) :
    periodicConvolution (a • f) g = a • periodicConvolution f g :=
  smul_convolution

theorem periodicConvolution_smul_right [Fact (0 < T)] (a : ℂ) (f g : C(AddCircle T, ℂ)) :
    periodicConvolution f (a • g) = a • periodicConvolution f g :=
  convolution_smul

/-- §16.4. Convolution with a character multiplies it by its Fourier coefficient. -/
theorem periodicConvolution_character [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (n : ℤ)
    (x : AddCircle T) :
    periodicConvolution f (fourier n) x = fourierCoeff f n * fourier n x := by
  rw [periodicConvolution_apply, fourierCoeff]
  have h (y : AddCircle T) : fourier n (x - y) = fourier n x * fourier (-n) y := by
    rw [fourier_apply, fourier_apply, fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg,
      AddCircle.toCircle_add, Circle.coe_mul, neg_smul]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [h, smul_eq_mul]
  ring

/-- Exercise 16.5.5. The polarized Parseval identity for continuous circle functions. -/
theorem circle_parseval_pair [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    circleInner f g = ∑' i : ℤ, fourierCoeff f i * star (fourierCoeff g i) := by
  rw [circleInner_eq_L2_inner, ← (fourierBasis (T := T)).repr.inner_map_map,
    lp.inner_eq_tsum]
  simp only [fourierBasis_repr, circleToL2, fourierCoeff_toLp, RCLike.inner_apply',
    Complex.star_def]
  exact tsum_congr fun _ => mul_comm _ _


/-- §16.4.1. Every continuous circle function has arbitrarily accurate trigonometric
polynomial approximations in the sup norm. -/
theorem exists_trigonometric_approximation [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ (Set.range (@fourier T)), ‖f - p‖ < ε := by
  have hf : f ∈ closure (↑(Submodule.span ℂ (Set.range (@fourier T))) :
      Set C(AddCircle T, ℂ)) := by
    change f ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure
    rw [trigonometric_polynomials_dense]
    exact Submodule.mem_top
  obtain ⟨p, hp, hpε⟩ := Metric.mem_closure_iff.1 hf ε hε
  exact ⟨p, hp, by simpa only [dist_eq_norm] using hpε⟩

/-- §16.3.7. Fourier coefficients agree with inner products against characters. -/
theorem circle_coefficient_inner [Fact (0 < T)] (f : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeff f n = circleInner f (fourier n) := by
  simp only [fourierCoeff, circleInner, fourier_neg, smul_eq_mul, Complex.star_def, mul_comm]

/-- §16.2.7(a,c,e). The L² norm on continuous maps is nondegenerate, satisfies the triangle
inequality, and is absolutely homogeneous. -/
theorem circle_l2_norm_eq_zero [Fact (0 < T)] (f : C(AddCircle T, ℂ)) :
    ‖circleToL2 f‖ = 0 ↔ f = 0 := by
  rw [norm_eq_zero]
  rw [← map_zero (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := T)) ℂ)]
  exact (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle).eq_iff

theorem circle_l2_norm_add_le [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) :
    ‖circleToL2 (f + g)‖ ≤ ‖circleToL2 f‖ + ‖circleToL2 g‖ := by
  simp only [circleToL2, map_add]
  exact norm_add_le _ _

theorem circle_l2_norm_smul [Fact (0 < T)] (a : ℂ) (f : C(AddCircle T, ℂ)) :
    ‖circleToL2 (a • f)‖ = ‖a‖ * ‖circleToL2 f‖ := by
  simp only [circleToL2, map_smul, norm_smul]

/-- Exercise 16.5.4. The character derivative multiplier at any positive period. -/
theorem lifted_character_deriv [Fact (0 < T)] (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => @fourier T n (y : AddCircle T))
      ((2 * Real.pi * Complex.I * n / T) * fourier n (x : AddCircle T)) x :=
  hasDerivAt_fourier T n x

/-- Exercise 16.5.2(b). The reciprocal-square series. The zero term is zero in Lean. -/
theorem basel_series :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hasSum_zeta_two

/-- Exercise 16.5.2(c). The reciprocal-fourth-power series. -/
theorem fourth_power_series :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 4) (Real.pi ^ 4 / 90) :=
  hasSum_zeta_four


/-- §16.1.1. A continuous periodic function descends uniquely to the quotient. -/
theorem continuous_periodic_descends {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f T) :
    ∃! g : C(AddCircle T, ℂ), ∀ x : ℝ, g (x : AddCircle T) = f x := by
  refine ⟨⟨hp.lift, continuous_coinduced_dom.mpr hf⟩, hp.lift_coe, ?_⟩
  intro g hg
  ext x
  induction x using QuotientAddGroup.induction_on with
  | _ y => exact (hg y).trans (hp.lift_coe y).symm

/-- Exercise 16.4.1. A function with a positive period and compact support is zero. -/
theorem compactly_supported_periodic_eq_zero {f : ℝ → ℂ} (hp : Function.Periodic f T)
    (hT : 0 < T) (hc : HasCompactSupport f) : f = 0 := by
  obtain ⟨b, hb⟩ := hc.bddAbove
  funext x
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - x) / T)
  have hbx : b < x + n • T := by
    rw [nsmul_eq_mul]
    linarith [(div_lt_iff₀ hT).mp hn]
  by_contra hne
  have hm : x + n • T ∈ Function.support f := by
    change f (x + n • T) ≠ 0
    rwa [hp.nsmul n x]
  exact (not_le_of_gt hbx) (hb (subset_closure hm))

/-- Exercise 16.5.3. The Fourier coefficient of a periodic convolution is
the product of the original coefficients, with normalized Haar measure. -/
theorem periodicConvolution_fourierCoeff [Fact (0 < T)] (f g : C(AddCircle T, ℂ)) (n : ℤ) :
    fourierCoeff (periodicConvolution f g) n = fourierCoeff f n * fourierCoeff g n := by
  let e : AddCircle T → ℂ := fourier (-n)
  let μ := AddCircle.haarAddCircle (T := T)
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hf : Integrable (fun x => e x * f x) μ :=
    circleIntegrable ((fourier (-n)).continuous.mul f.continuous)
  have hg : Integrable (fun x => e x * g x) μ :=
    circleIntegrable ((fourier (-n)).continuous.mul g.continuous)
  change (∫ x, e x * (∫ y, f y * g (x - y) ∂μ) ∂μ) =
    (∫ x, e x * f x ∂μ) * (∫ x, e x * g x ∂μ)
  have hfactor (x y : AddCircle T) : e x = e y * e (x - y) := by
    change fourier (-n) x = fourier (-n) y * fourier (-n) (x - y)
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      ← smul_add, add_sub_cancel]
  calc
    _ = ∫ x, convolution (fun y => e y * f y) (fun y => e y * g y) L μ x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change e x * (f y * g (x - y)) = (e y * f y) * (e (x - y) * g (x - y))
      rw [hfactor x y]
      ac_rfl
    _ = _ := integral_convolution L hf hg


/-- §16.3.6. A finite trigonometric polynomial has exactly its specified
coefficients on its support, and zero coefficients outside it. -/
theorem continuous_trig_polynomial_coefficients [Fact (0 < T)]
    (a : ℤ → ℂ) (s : Finset ℤ) (k : ℤ) :
    fourierCoeff (⇑(∑ j ∈ s, a j • fourier (T := T) j : C(AddCircle T, ℂ))) k =
      if k ∈ s then a k else 0 := by
  rw [circle_coefficient_inner, circleInner_eq_L2_inner]
  simp only [circleToL2, map_sum, map_smul]
  change ⟪fourierLp (T := T) 2 k, ∑ j ∈ s, a j • fourierLp (T := T) 2 j⟫_ℂ = _
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    exact finite_fourier_coefficient a s hk
  · rw [if_neg hk, inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hkj : k ≠ j := fun he => hk (he ▸ hj)
    rw [inner_smul_right, orthonormal_iff_ite.mp (characters_orthonormal (T := T)),
      if_neg hkj, mul_zero]

/-- §16.4.4. Convolution against a finite trigonometric polynomial multiplies
each coefficient by the matching Fourier coefficient of the other factor. -/
theorem periodicConvolution_trig_polynomial [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (a : ℤ → ℂ) (s : Finset ℤ) (x : AddCircle T) :
    periodicConvolution f (∑ j ∈ s, a j • fourier j) x =
      ∑ j ∈ s, (a j * fourierCoeff f j) * fourier j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicConvolution_apply]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, periodicConvolution_add_right,
      Pi.add_apply, periodicConvolution_smul_right, Pi.smul_apply,
      periodicConvolution_character, ih, smul_eq_mul, mul_assoc]

end AnalysisII.Chapter16

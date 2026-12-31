import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Real.Pi.Leibniz
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.PowerSeries.Basic

open Filter
open scoped BigOperators Topology ENNReal NNReal

namespace AnalysisII.Chapter15

/-- §15.2. The real geometric power series on the open unit interval. -/
theorem geometric_power_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ :=
  hasSum_geometric_of_abs_lt_one hx

/-- §15.4. The coefficients of a product are given by the Cauchy convolution. -/
theorem coefficient_mul {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff R n (f * g) =
      ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff R p.1 f * PowerSeries.coeff R p.2 g :=
  PowerSeries.coeff_mul n f g

/-- §15.5. The exponential function admits its usual Taylor expansion. -/
theorem exponential_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ x

/-- §15.7. The square identity for the real trigonometric functions. -/
theorem sin_cos_identity (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq x

/-- §15.3. Abel's limit theorem, normalized to the endpoint 1. -/
theorem abel_limit {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 L) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha

/-- §15.5. Logarithm inverts the exponential on positive inputs. -/
theorem exponential_of_log {x : ℝ} (hx : 0 < x) : Real.exp (Real.log x) = x :=
  Real.exp_log hx

/-- §15.6. Complex modulus is multiplicative. -/
theorem complex_modulus_mul (z w : ℂ) : ‖z * w‖ = ‖z‖ * ‖w‖ :=
  norm_mul z w


/-- §15.1. Radius of a scalar real power series, viewed as an extended nonnegative real. -/
noncomputable def powerSeriesRadius (c : ℕ → ℝ) : ℝ≥0∞ :=
  (FormalMultilinearSeries.ofScalars ℝ c).radius

/-- §15.1.6(a). Outside the radius the terms cannot form a convergent series. -/
theorem powerSeries_not_summable {c : ℕ → ℝ} {a x : ℝ}
    (hx : powerSeriesRadius c < ‖x - a‖₊) :
    ¬ Summable (fun n => c n * (x - a) ^ n) := by
  intro hs
  have ht := hs.tendsto_atTop_zero.norm
  simp only [norm_zero, norm_mul, norm_pow] at ht
  apply not_le_of_gt hx
  apply (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_tendsto
  simpa only [FormalMultilinearSeries.ofScalars_norm] using ht

/-- §15.1.6(b). Inside the radius the series is absolutely convergent. -/
theorem powerSeries_summable_norm {c : ℕ → ℝ} {a x : ℝ}
    (hx : (‖x - a‖₊ : ℝ≥0∞) < powerSeriesRadius c) :
    Summable (fun n => ‖c n * (x - a) ^ n‖) := by
  simpa only [norm_mul, norm_pow, FormalMultilinearSeries.ofScalars_norm] using
    (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_mul_pow hx

/-- §15.1.6(c). Uniform convergence on every smaller closed interval about the center. -/
theorem powerSeries_uniformlyOn {c : ℕ → ℝ} (a : ℝ) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < powerSeriesRadius c) :
    TendstoUniformlyOn (fun N (x : ℝ) => ∑ n ∈ Finset.range N, c n * (x - a) ^ n)
      (fun x => ∑' n, c n * (x - a) ^ n) atTop (Metric.closedBall a r) := by
  have hs : Summable (fun n => ‖c n‖ * (r : ℝ) ^ n) := by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_mul_pow hr
  apply tendstoUniformlyOn_tsum_nat hs
  intro n x hx
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx n) (norm_nonneg _)

/-- §15.2.6–7. A real analytic function is smooth at the analytic point. -/
theorem analytic_smooth_at {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    ContDiffAt ℝ ⊤ f a :=
  hf.contDiffAt

/-- §15.2.12. Two analytic expansions at the same center have equal coefficients. -/
theorem powerSeries_coefficients_unique {f : ℝ → ℝ} {a : ℝ} {c d : ℕ → ℝ}
    (hc : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) a)
    (hd : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ d) a) : c = d :=
  FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ (hc.eq_formalMultilinearSeries hd)

/-- §15.5.2(a). The exponential series is absolutely convergent at every real argument. -/
theorem exponential_series_absolute (x : ℝ) :
    Summable (fun n : ℕ => ‖x ^ n / n.factorial‖) := by
  have h := (exponential_series |x|).summable
  simpa [Real.norm_eq_abs, abs_div, abs_pow] using h

/-- §15.5.2(b,c). The exponential is its own derivative and antiderivative. -/
theorem exponential_derivative (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x :=
  Real.hasDerivAt_exp x

theorem exponential_intervalIntegral (a b : ℝ) :
    (∫ x in a..b, Real.exp x) = Real.exp b - Real.exp a :=
  integral_exp

/-- §15.5.2(d–f). The exponential addition law and strict monotonicity. -/
theorem exponential_add (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y :=
  Real.exp_add x y

theorem exponential_neg (x : ℝ) : Real.exp (-x) = (Real.exp x)⁻¹ :=
  Real.exp_neg x

theorem exponential_strictMono : StrictMono Real.exp :=
  Real.exp_strictMono

/-- §15.5.6(a). Derivative and definite integral identities for the logarithm. -/
theorem logarithm_derivative {x : ℝ} (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x :=
  Real.hasDerivAt_log hx.ne'

theorem integral_reciprocal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, x⁻¹) = Real.log b - Real.log a := by
  rw [integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']

/-- §15.5.6(b,d). Logarithms turn multiplication into addition and powers into scaling. -/
theorem logarithm_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul hx.ne' hy.ne'

theorem logarithm_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.log (x ^ y) = y * Real.log x :=
  Real.log_rpow hx y

/-- §15.5.6(e). The logarithm power series, indexed from degree one. -/
theorem logarithm_one_sub_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1)) (-Real.log (1 - x)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one hx

/-- Exercise 15.5.6. The logarithm is real analytic on the positive reals. -/
theorem logarithm_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.log x :=
  analyticAt_log hx

/-- §15.6.7 and Exercise 15.6.3. Reconstruct a complex number from its two coordinates. -/
theorem complex_coordinates (z : ℂ) : (z.re : ℂ) + z.im * Complex.I = z :=
  Complex.re_add_im z

/-- §15.6.11. The triangle inequality for complex modulus. -/
theorem complex_modulus_triangle (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ :=
  norm_add_le z w

/-- Exercise 15.6.13. The complex plane satisfies Heine–Borel. -/
theorem complex_compact_iff (s : Set ℂ) : IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- §15.7.2(b). Derivatives of sine and cosine. -/
theorem sine_derivative (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x :=
  Real.hasDerivAt_sin x

theorem cosine_derivative (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x :=
  Real.hasDerivAt_cos x

/-- §15.7.2(d). The sine and cosine addition laws. -/
theorem sine_add (x y : ℝ) :
    Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y :=
  Real.sin_add x y

theorem cosine_add (x y : ℝ) :
    Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y :=
  Real.cos_add x y

/-- §15.7.2(f). Euler's formula for real arguments. -/
theorem euler_formula (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = Real.cos x + Real.sin x * Complex.I := by
  simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (x : ℂ)

/-- §15.7.5. Shift, periodicity and zero sets of the trigonometric functions. -/
theorem sine_shift_pi (x : ℝ) : Real.sin (x + Real.pi) = -Real.sin x :=
  Real.sin_add_pi x

theorem cosine_shift_pi (x : ℝ) : Real.cos (x + Real.pi) = -Real.cos x :=
  Real.cos_add_pi x

theorem sine_periodic : Function.Periodic Real.sin (2 * Real.pi) :=
  Real.sin_periodic

theorem cosine_periodic : Function.Periodic Real.cos (2 * Real.pi) :=
  Real.cos_periodic

theorem sine_zero_iff (x : ℝ) : Real.sin x = 0 ↔ ∃ k : ℤ, (k : ℝ) * Real.pi = x :=
  Real.sin_eq_zero_iff

theorem cosine_zero_iff (x : ℝ) : Real.cos x = 0 ↔ ∃ k : ℤ, x = (2 * k + 1) * Real.pi / 2 :=
  Real.cos_eq_zero_iff


/-- §15.2.10. A local power series expansion has the Taylor coefficients of its sum. -/
theorem powerSeries_taylor_coefficients {f : ℝ → ℝ} {a : ℝ} {c : ℕ → ℝ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) a) (n : ℕ) :
    iteratedDeriv n f a = n.factorial * c n := by
  have heq := congrFun (powerSeries_coefficients_unique h h.analyticAt.hasFPowerSeriesAt) n
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  exact ((eq_div_iff hfac).mp heq).symm.trans (mul_comm _ _)

/-- §15.3.2 and Exercise 15.3.1. The finite summation-by-parts identity. -/
theorem summation_by_parts_finite (a b : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n) +
      (∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n)) =
      a N * b N - a 0 * b 0 := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_add_add_comm, hN]
    ring


/-- §15.3.2. Infinite summation by parts, using the order of summation in the book. -/
theorem summation_by_parts {a b : ℕ → ℝ} {A B L : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, (a (n + 1) - a n) * b n) atTop (𝓝 L)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a (n + 1) * (b (n + 1) - b n)) atTop
      (𝓝 (A * B - a 0 * b 0 - L)) := by
  apply (((ha.mul hb).sub_const (a 0 * b 0)).sub h).congr
  intro N
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (summation_by_parts_finite a b N))).symm

/-- §15.4.1. The product of two absolutely convergent scalar series has the Cauchy expansion. -/
theorem scalar_powerSeries_product {c d : ℕ → ℝ} {x : ℝ}
    (hc : Summable (fun n => ‖c n * x ^ n‖)) (hd : Summable (fun n => ‖d n * x ^ n‖)) :
    (∑' n, c n * x ^ n) * (∑' n, d n * x ^ n) =
      ∑' n, (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * x ^ n := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hc hd]
  refine tsum_congr fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

/-- §15.5.2(e). The exponential starts at one and remains positive. -/
theorem exponential_zero_and_pos (x : ℝ) : Real.exp 0 = 1 ∧ 0 < Real.exp x :=
  ⟨Real.exp_zero, Real.exp_pos x⟩

/-- §15.5.6(c). The logarithm of one is zero and taking reciprocals changes sign. -/
theorem logarithm_one_and_inv (x : ℝ) : Real.log 1 = 0 ∧ Real.log x⁻¹ = -Real.log x :=
  ⟨Real.log_one, Real.log_inv x⟩

/-- §15.6.7. A complex number has unique real and imaginary coordinates. -/
theorem complex_coordinates_unique (z : ℂ) :
    ∃! p : ℝ × ℝ, (p.1 : ℂ) + p.2 * Complex.I = z := by
  refine ⟨(z.re, z.im), Complex.re_add_im z, ?_⟩
  rintro ⟨x, y⟩ heq
  congr 1
  · simpa using congrArg Complex.re heq
  · simpa using congrArg Complex.im heq

/-- §15.6.13. Complex convergence is convergence of both coordinates. -/
theorem complex_tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → ℂ} {z : ℂ} :
    Tendsto f l (𝓝 z) ↔ Tendsto (fun n => (f n).re) l (𝓝 z.re) ∧
      Tendsto (fun n => (f n).im) l (𝓝 z.im) := by
  constructor
  · intro h
    exact ⟨(Complex.continuous_re.tendsto z).comp h, (Complex.continuous_im.tendsto z).comp h⟩
  · rintro ⟨hr, hi⟩
    have h := ((Complex.continuous_ofReal.tendsto _).comp hr).add
      (((Complex.continuous_ofReal.tendsto _).comp hi).mul_const Complex.I)
    simpa only [Function.comp_apply, Complex.re_add_im] using h

/-- Exercise 15.6.7. Conjugation commutes with complex division. -/
theorem complex_conj_div (z w : ℂ) : star (z / w) = star z / star w :=
  map_div₀ (starRingEnd ℂ) _ _

/-- Exercises 15.6.10 and 15.6.12. The complex plane is complete and connected. -/
theorem complex_complete : CompleteSpace ℂ := inferInstance

theorem complex_connected : ConnectedSpace ℂ := inferInstance

/-- §15.7.2(c,e). The parity and initial-value identities. -/
theorem sine_odd_cosine_even (x : ℝ) :
    Real.sin (-x) = -Real.sin x ∧ Real.cos (-x) = Real.cos x :=
  ⟨Real.sin_neg x, Real.cos_neg x⟩

theorem trigonometric_initial_values : Real.sin 0 = 0 ∧ Real.cos 0 = 1 :=
  ⟨Real.sin_zero, Real.cos_zero⟩

/-- §15.7.3. Sine has a positive zero. -/
theorem sine_has_positive_zero : ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 :=
  ⟨Real.pi, Real.pi_pos, Real.sin_pi⟩


/-- §15.1.6(d). The derivative has the coefficientwise differentiated power series
on the same ball. -/
theorem powerSeries_derivative_onBall {c : ℕ → ℝ} {a : ℝ} {R : ℝ≥0∞}
    {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) a R) :
    HasFPowerSeriesOnBall (deriv f)
      (FormalMultilinearSeries.ofScalars ℝ (fun n => (n + 1) * c (n + 1))) a R := by
  let eval : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have h := eval.comp_hasFPowerSeriesOnBall hf.fderiv
  have hseries :
      eval.compFormalMultilinearSeries (FormalMultilinearSeries.ofScalars ℝ c).derivSeries =
        FormalMultilinearSeries.ofScalars ℝ (fun n => (n + 1) * c (n + 1)) := by
    funext n
    ext v
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff_ofScalars]
    congr 1
    change (FormalMultilinearSeries.ofScalars ℝ c).derivSeries.coeff n 1 =
      (n + 1 : ℝ) * c (n + 1)
    rw [FormalMultilinearSeries.derivSeries_coeff_one,
      FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hseries] at h
  exact h

/-- §15.1.6(d). On every smaller closed interval, the differentiated series converges
uniformly to the derivative. -/
theorem powerSeries_derivative_uniformlyOn {c : ℕ → ℝ} {a : ℝ} {R : ℝ≥0∞} {r : ℝ≥0}
    {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) a R)
    (hr : (r : ℝ≥0∞) < R) :
    TendstoUniformlyOn
      (fun N (x : ℝ) => ∑ n ∈ Finset.range N, (n + 1) * c (n + 1) * (x - a) ^ n)
      (deriv f) atTop (Metric.closedBall a r) := by
  have hd := powerSeries_derivative_onBall hf
  have hu := powerSeries_uniformlyOn
    (c := fun n => (n + 1) * c (n + 1)) a (hr.trans_le hd.r_le)
  refine hu.congr_right fun x hx => ?_
  have hnorm : (‖x - a‖₊ : ℝ≥0∞) < R :=
    lt_of_le_of_lt (by exact_mod_cast (show ‖x - a‖ ≤ (r : ℝ) from hx)) hr
  have hball : x ∈ EMetric.ball a R := by
    change edist x a < R
    rwa [edist_nndist, nndist_eq_nnnorm]
  have hsum := hd.hasSum_sub hball
  calc
    _ = ∑' n : ℕ, (x - a) ^ n * ((n + 1) * c (n + 1)) := tsum_congr fun _ => mul_comm _ _
    _ = _ := by
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hsum.tsum_eq

open MeasureTheory Set in
/-- §15.1.6(e). On a closed interval inside a smaller radius, integration is termwise. -/
theorem powerSeries_intervalIntegral {c : ℕ → ℝ} {a y z : ℝ} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < powerSeriesRadius c) (hI : uIcc y z ⊆ Metric.closedBall a r) :
    HasSum (fun n : ℕ => c n * ((z - a) ^ (n + 1) - (y - a) ^ (n + 1)) / (n + 1))
      (∫ x in y..z, ∑' n, c n * (x - a) ^ n) := by
  have hs : Summable (fun n => ‖c n‖ * (r : ℝ) ^ n) := by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℝ c).summable_norm_mul_pow hr
  have hbound {x : ℝ} (hx : x ∈ uIcc y z) (n : ℕ) :
      ‖c n * (x - a) ^ n‖ ≤ ‖c n‖ * (r : ℝ) ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hI hx) _) (norm_nonneg _)
  have hc : ∀ n : ℕ, Continuous (fun x : ℝ => c n * (x - a) ^ n) :=
    fun n => continuous_const.mul ((continuous_id.sub continuous_const).pow n)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := y) (b := z) (F := fun n x => c n * (x - a) ^ n)
    (f := fun x => ∑' n, c n * (x - a) ^ n)
    (fun n _ => ‖c n‖ * (r : ℝ) ^ n) (fun n => (hc n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun _ hx => hbound (uIoc_subset_uIcc hx) n)
    (Eventually.of_forall fun _ _ => hs) intervalIntegrable_const
    (Eventually.of_forall fun _ hx =>
      ((Summable.of_norm_bounded _ hs (hbound (uIoc_subset_uIcc hx)))).hasSum)
  convert hsum using 1
  funext n
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => t ^ n) a, integral_pow]
  ring


/-- §15.3.1. Abel's theorem at the right endpoint of an arbitrarily centered interval. -/
theorem abel_limit_right {c : ℕ → ℝ} {a R L : ℝ} (hR : 0 < R)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * R ^ n) atTop (𝓝 L)) :
    Tendsto (fun x => ∑' n, c n * (x - a) ^ n) (𝓝[<] (a + R)) (𝓝 L) := by
  have ht : Tendsto (fun x : ℝ => (x - a) / R) (𝓝[<] (a + R)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
    · convert (((continuous_id.sub continuous_const).div_const R).tendsto (a + R)).mono_left
        nhdsWithin_le_nhds using 1
      simp [hR.ne']
    · exact (div_lt_iff₀ hR).2 (by simpa only [one_mul, sub_lt_iff_lt_add, add_comm] using hx)
  refine ((abel_limit h).comp ht).congr fun x => ?_
  refine tsum_congr fun n => ?_
  simp only [Function.comp_apply]
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hR.ne']

/-- §15.3.1. Abel's theorem at the left endpoint of an arbitrarily centered interval. -/
theorem abel_limit_left {c : ℕ → ℝ} {a R L : ℝ} (hR : 0 < R)
    (h : Tendsto (fun N => ∑ n ∈ Finset.range N, c n * (-R) ^ n) atTop (𝓝 L)) :
    Tendsto (fun x => ∑' n, c n * (x - a) ^ n) (𝓝[>] (a - R)) (𝓝 L) := by
  have ht : Tendsto (fun x : ℝ => (a - x) / R) (𝓝[>] (a - R)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
    · convert (((continuous_const.sub continuous_id).div_const R).tendsto (a - R)).mono_left
        nhdsWithin_le_nhds using 1
      simp [hR.ne']
    · exact (div_lt_iff₀ hR).2 (by simpa only [one_mul, sub_lt_comm] using hx)
  refine ((abel_limit h).comp ht).congr fun x => ?_
  refine tsum_congr fun n => ?_
  simp only [Function.comp_apply]
  rw [mul_assoc, ← mul_pow, neg_mul, mul_div_cancel₀ _ hR.ne', neg_sub]

/-- §15.5.2(a). The standard real exponential is analytic at every real point. -/
theorem exponential_analytic (x : ℝ) : AnalyticAt ℝ Real.exp x :=
  analyticAt_rexp

/-- §15.5.4 and Exercise 15.5.3. Natural exponential equals real powers of e. -/
theorem exponential_base_e (x : ℝ) : Real.exp 1 ^ x = Real.exp x :=
  Real.exp_one_rpow x

/-- §15.6.15 and Exercise 15.6.16. The complex exponential is the sum of an absolutely
convergent power series. -/
theorem complex_exp_series (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / n.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp ℂ z

theorem complex_exp_series_absolute (z : ℂ) :
    Summable (fun n : ℕ => ‖z ^ n / n.factorial‖) := by
  have h := (exponential_series ‖z‖).summable
  simpa only [norm_div, norm_pow, Complex.norm_natCast] using h

/-- Exercise 15.6.16. The addition law for the complex exponential. -/
theorem complex_exp_add (z w : ℂ) : Complex.exp (z + w) = Complex.exp z * Complex.exp w :=
  Complex.exp_add z w


/-- Exercise 15.5.8: positive exponential growth dominates real powers. -/
theorem exponential_over_power_tendsto_atTop (m : ℝ) :
    Tendsto (fun x : ℝ => Real.exp x / x ^ m) atTop atTop :=
  tendsto_exp_div_rpow_atTop m

/-- Exercise 15.5.10: real exponentiation is jointly continuous for positive bases. -/
theorem real_power_joint_continuity :
    ContinuousOn (fun p : ℝ × ℝ => p.1 ^ p.2) {p | 0 < p.1} :=
  fun p hp => (Real.continuousAt_rpow_of_ne p (ne_of_gt hp)).continuousWithinAt

/-- Theorem 15.7.4: π is the least strictly positive zero of sine. -/
theorem pi_least_positive_sine_zero :
    IsLeast {x : ℝ | 0 < x ∧ Real.sin x = 0} Real.pi := by
  refine ⟨⟨Real.pi_pos, Real.sin_pi⟩, fun x hx => le_of_not_gt fun h => ?_⟩
  exact (Real.sin_pos_of_pos_of_lt_pi hx.1 h).ne' hx.2

/-- Exercise 15.7.5: positive polar coordinates determine the radius
and determine the angle up to an integer multiple of 2π. -/
theorem polar_eq_implies_radius_and_angle {r s θ α : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r : ℂ) * Complex.exp (θ * Complex.I) = s * Complex.exp (α * Complex.I)) :
    r = s ∧ ∃ k : ℤ, θ = α + 2 * Real.pi * k := by
  have hrs : r = s := by
    simpa only [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_of_nonneg hs.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] using congrArg (fun z : ℂ => ‖z‖) h
  subst s
  have h₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ h₀ h)
  refine ⟨rfl, k, ?_⟩
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im, mul_comm, mul_assoc, mul_left_comm] at hi ⊢
  exact hi

/-- Exercise 15.7.6: existence and uniqueness of the principal polar representation. -/
theorem principal_polar_representation {z : ℂ} (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Set.Ioc (-Real.pi) Real.pi ∧
      (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) = z := by
  refine ⟨(‖z‖, z.arg), ⟨norm_pos_iff.mpr hz, Complex.arg_mem_Ioc z,
    Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
  rintro ⟨r, θ⟩ ⟨hr, hθ, he⟩
  apply Prod.ext
  · simpa only [norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one] using congrArg (fun w : ℂ => ‖w‖) he
  · rw [← he, Complex.exp_mul_I]
    exact (Complex.arg_mul_cos_add_sin_mul_I hr hθ).symm

/-- Exercise 15.7.7: de Moivre's identities for integer powers. -/
theorem de_moivre_coordinates (θ : ℝ) (n : ℤ) :
    let z := ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ n
    z.re = Real.cos ((n : ℝ) * θ) ∧ z.im = Real.sin ((n : ℝ) * θ) := by
  dsimp only
  have he : (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ n) =
      Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
      ← Complex.exp_int_mul, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, zero_sub, neg_zero, add_zero, zero_add, sub_zero, and_self]

/-- Exercise 15.7.8: derivative, strict increase, endpoints, and bijectivity of
tangent on its principal interval, together with the derivative of arctangent. -/
theorem principal_tangent_calculus :
    let s := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    (∀ x ∈ s, HasDerivAt Real.tan (1 + Real.tan x ^ 2) x) ∧
      StrictMonoOn Real.tan s ∧
      Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop ∧
      Tendsto Real.tan (𝓝[>] (-(Real.pi / 2))) atBot ∧
      Function.Bijective (fun x : s => Real.tan x) ∧
      (∀ y : ℝ, Real.arctan y ∈ s ∧ Real.tan (Real.arctan y) = y ∧
        HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y) := by
  dsimp only
  refine ⟨?_, Real.strictMonoOn_tan, Real.tendsto_tan_pi_div_two,
    Real.tendsto_tan_neg_pi_div_two, Real.tanOrderIso.bijective, ?_⟩
  · intro x hx
    have he := congrArg (fun y : ℝ => y⁻¹) (Real.inv_one_add_tan_sq (Real.cos_pos_of_mem_Ioo hx).ne')
    simpa only [one_div, ← he, inv_inv] using Real.hasDerivAt_tan_of_mem_Ioo hx
  · intro y
    exact ⟨Real.arctan_mem_Ioo y, Real.tan_arctan y, Real.hasDerivAt_arctan y⟩


/-- Exercise 15.5.7. A positive solution of the exponential differential equation
is a positive multiple of exp. Differentiability suffices. -/
theorem positive_exponential_ode {f : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f x) x)
    (hpos : 0 < f 0) : ∃ C > 0, ∀ x, f x = C * Real.exp x := by
  let g := fun x => f x * Real.exp (-x)
  have hg (x : ℝ) : HasDerivAt g 0 x := by
    have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
    convert (hf x).mul he using 1
    simp only [id_eq, mul_neg, mul_one, Function.comp_apply]
    ring
  refine ⟨f 0, hpos, fun x => ?_⟩
  have hh : g x = g 0 := is_const_of_deriv_eq_zero
    (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  change f x * Real.exp (-x) = f 0 * Real.exp (-(0 : ℝ)) at hh
  rw [neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv] at hh
  exact (div_eq_iff (Real.exp_pos x).ne').mp hh

/-- Exercise 15.7.9. The arctangent series converges absolutely for |x| < 1. -/
theorem arctangent_power_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (2 * n + 1)) (Real.arctan x) := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    Real.hasSum_arctan (show ‖x‖ < 1 by simpa only [Real.norm_eq_abs] using hx)

/-- Exercise 15.7.9. Leibniz's endpoint series, with ordinary partial sums,
and the two numerical bounds on π. -/
theorem leibniz_series_and_pi_bounds :
    Tendsto (fun N => ∑ n ∈ Finset.range N, 4 * ((-1 : ℝ) ^ n / (2 * n + 1))) atTop (𝓝 Real.pi) ∧
      4 - 4 / 3 < Real.pi ∧ Real.pi < 4 := by
  refine ⟨?_, ?_, Real.pi_lt_four⟩
  · have h := Real.tendsto_sum_pi_div_four.const_mul (4 : ℝ)
    have he : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
    simpa only [Finset.mul_sum, he] using h
  · linarith [Real.pi_gt_three]


/-- Exercise 15.5.4. The glued exponential is smooth and flat at zero,
but has no convergent power series there. -/
theorem smooth_flat_exponential_not_analytic :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expNegInvGlue ∧ (∀ n : ℕ, iteratedDeriv n expNegInvGlue 0 = 0) ∧
      ¬ AnalyticAt ℝ expNegInvGlue 0 := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expNegInvGlue := expNegInvGlue.contDiff
  have hn (n : ℕ) {x : ℝ} (hx : x < 0) : iteratedDeriv n expNegInvGlue x = 0 := by
    induction n generalizing x with
    | zero => simpa only [iteratedDeriv_zero] using expNegInvGlue.zero_of_nonpos hx.le
    | succ n ih =>
      have he : iteratedDeriv n expNegInvGlue =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds hx).mono fun _ hy => ih hy
      rw [iteratedDeriv_succ, he.deriv_eq, deriv_const]
  refine ⟨hs, fun n => ?_, fun ha => ?_⟩
  · have hc : Continuous (iteratedDeriv n expNegInvGlue) :=
      (contDiff_iff_iteratedDeriv.mp hs).1 n le_top
    have hclosed : IsClosed {x | iteratedDeriv n expNegInvGlue x = 0} :=
      isClosed_eq hc continuous_const
    have hsub : Set.Iio (0 : ℝ) ⊆ {x | iteratedDeriv n expNegInvGlue x = 0} := fun _ hx => hn n hx
    have hzero : (0 : ℝ) ∈ closure (Set.Iio (0 : ℝ)) := by
      rw [closure_Iio]
      exact (show (0 : ℝ) ≤ 0 from le_rfl)
    exact closure_minimal hsub hclosed hzero
  · have hleft : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun _ hx => hx.ne
    have hz : ∀ᶠ x in 𝓝[<] (0 : ℝ), expNegInvGlue x = 0 :=
      eventually_nhdsWithin_of_forall fun _ hx => expNegInvGlue.zero_of_nonpos hx.le
    have hzero := ha.frequently_zero_iff_eventually_zero.mp (hz.frequently.filter_mono hleft)
    have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < expNegInvGlue x :=
      eventually_nhdsWithin_of_forall fun _ hx => expNegInvGlue.pos_of_pos hx
    obtain ⟨x, hzx, hpx⟩ := ((hzero.filter_mono nhdsWithin_le_nhds).and hpos).exists
    exact hpx.ne' hzx

end AnalysisII.Chapter15

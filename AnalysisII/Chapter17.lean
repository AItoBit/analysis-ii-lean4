import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
open Filter Set Function
open scoped Topology NNReal

namespace AnalysisII.Chapter17

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- §17.2. A continuous linear map is its own Fréchet derivative. -/
theorem derivative_of_linear (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt L L x :=
  L.hasFDerivAt

/-- §17.4. The chain rule for Fréchet derivatives. -/
theorem chain_rule {f : E → F} {g : F → G} {x : E}
    {df : E →L[ℝ] F} {dg : F →L[ℝ] G}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg (f x)) :
    HasFDerivAt (g ∘ f) (dg.comp df) x :=
  hg.comp x hf

/-- §17.6. A contraction of a nonempty complete metric space has a unique fixed point. -/
theorem banach_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) :
    ∃! x, f x = x :=
  ⟨ContractingWith.fixedPoint f hf, hf.fixedPoint_isFixedPt, fun _ hx => hf.fixedPoint_unique hx⟩

/-- §17.7. The local inverse has the inverse linear map as strict derivative. -/
theorem local_inverse_derivative [CompleteSpace E] {f : E → F} {x : E}
    {L : E ≃L[ℝ] F} (h : HasStrictFDerivAt f (L : E →L[ℝ] F) x) :
    HasStrictFDerivAt (h.localInverse f L x) (L.symm : F →L[ℝ] E) (f x) :=
  h.to_localInverse

/-- 17.1.13. Every linear map on finite coordinates has a unique representing matrix. -/
theorem linear_map_unique_matrix {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (T : (n → ℝ) →ₗ[ℝ] (m → ℝ)) :
    ∃! M : Matrix m n ℝ, Matrix.toLin' M = T :=
  ⟨LinearMap.toMatrix' T, Matrix.toLin'.apply_symm_apply T,
    fun _ h => Matrix.toLin'.injective (h.trans (Matrix.toLin'.apply_symm_apply T).symm)⟩

/-- 17.1.16 and Exercise 17.1.3. Matrix multiplication represents composition. -/
theorem matrix_product_represents_comp {m n k : Type*}
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    Matrix.toLin' (A * B) = (Matrix.toLin' A).comp (Matrix.toLin' B) :=
  Matrix.toLin'_mul A B

/-- Exercise 17.1.4. The operator norm is a global linear bound. -/
theorem linear_operator_bound (L : E →L[ℝ] F) (x : E) :
    ‖L x‖ ≤ ‖L‖ * ‖x‖ :=
  L.le_opNorm x

/-- 17.2.1. A real derivative on a subset is the limit of secant slopes there. -/
theorem derivative_within_iff_slope {s : Set ℝ} {f : ℝ → ℝ} {x d : ℝ} :
    HasDerivWithinAt f d s x ↔ Tendsto (slope f x) (𝓝[s \ {x}] x) (𝓝 d) :=
  hasDerivWithinAt_iff_tendsto_slope

/-- 17.2.4 and Exercise 17.2.2. Uniqueness at an interior point. -/
theorem derivative_unique_at_interior {s : Set E} {f : E → F} {x : E} {A B : E →L[ℝ] F}
    (hs : x ∈ interior s) (hA : HasFDerivWithinAt f A s x) (hB : HasFDerivWithinAt f B s x) :
    A = B := by
  have hn := mem_interior_iff_mem_nhds.1 hs
  exact (hA.hasFDerivAt hn).unique (hB.hasFDerivAt hn)

/-- 17.3.1 and 17.3.5. Differentiating a line restriction recovers the directional derivative. -/
theorem derivative_along_line {f : E → F} {x : E} {A : E →L[ℝ] F}
    (hf : HasFDerivAt f A x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (A v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact HasFDerivAt.comp_hasDerivAt (x := 0) (by simpa using hf) hl

/-- 17.3.7. Coordinate partial derivatives are directional derivatives along basis vectors. -/
theorem coordinate_partial_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → F} {x : ι → ℝ} {A : (ι → ℝ) →L[ℝ] F}
    (hf : HasFDerivAt f A x) (i : ι) :
    HasDerivAt (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) (A (Pi.single i 1)) 0 :=
  derivative_along_line hf _

/-- Exercise 17.4.2. Differentiability within a subset implies continuity there. -/
theorem derivative_implies_continuousWithin {s : Set E} {f : E → F} {x : E} {A : E →L[ℝ] F}
    (hf : HasFDerivWithinAt f A s x) : ContinuousWithinAt f s x :=
  hf.continuousWithinAt

/-- Exercise 17.4.4. The quotient rule for real-valued functions of several variables. -/
theorem quotient_rule {f g : E → ℝ} {x : E} {df dg : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hy : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      ((g x)⁻¹ • df - (f x / g x ^ 2) • dg) x := by
  have hi := (hasFDerivAt_inv hy).comp x hg
  rw [show (fun y => f y / g y) = (fun y => f y * (g y)⁻¹) by simp only [div_eq_mul_inv]]
  convert hf.mul hi using 1
  ext y
  simp [div_eq_mul_inv]
  ring

/-- 17.5.4. The second Fréchet derivative is symmetric at a twice continuously differentiable point. -/
theorem clairaut_symmetry {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ v w : E, (fderiv ℝ (fderiv ℝ f) x) v w = (fderiv ℝ (fderiv ℝ f) x) w v := by
  exact hf.isSymmSndFDerivAt (by simp)

/-- Exercise 17.6.6. A contraction is uniformly continuous. -/
theorem contraction_uniformly_continuous {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {f : X → X} (hf : ContractingWith K f) : UniformContinuous f :=
  hf.2.uniformContinuous

/-- 17.6.4 and Exercise 17.6.7. Fixed-point iteration converges from any starting point. -/
theorem contraction_iterations_converge {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} {f : X → X} (hf : ContractingWith K f) (x : X) :
    Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 (ContractingWith.fixedPoint f hf)) :=
  hf.tendsto_iterate_fixedPoint x

/-- Exercise 17.6.8. The fixed points of uniformly close contractions are close. -/
theorem contraction_fixed_point_stability {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {K L : ℝ≥0} {f g : X → X} (hf : ContractingWith K f)
    (hg : ContractingWith L g) {ε : ℝ} (h : ∀ x, dist (f x) (g x) ≤ ε) :
    dist (ContractingWith.fixedPoint f hf) (ContractingWith.fixedPoint g hg) ≤
      ε / (1 - (max K L : ℝ≥0)) := by
  let a := ContractingWith.fixedPoint f hf
  let b := ContractingWith.fixedPoint g hg
  have ha : f a = a := hf.fixedPoint_isFixedPt
  have hb : g b = b := hg.fixedPoint_isFixedPt
  have hK : (K : ℝ) < 1 := by exact_mod_cast hf.1
  have hL : (L : ℝ) < 1 := by exact_mod_cast hg.1
  have hM : ((max K L : ℝ≥0) : ℝ) < 1 := by exact_mod_cast max_lt hf.1 hg.1
  apply (le_div_iff₀ (sub_pos.mpr hM)).2
  have htri := dist_triangle (f a) (f b) (g b)
  rw [ha, hb] at htri
  have hdist : dist (f a) (f b) ≤ (K : ℝ) * dist a b := hf.2.dist_le_mul a b
  rw [ha] at hdist
  have hcomp := h b
  rw [hb] at hcomp
  have hmono : (K : ℝ) * dist a b ≤ ((max K L : ℝ≥0) : ℝ) * dist a b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K L) dist_nonneg
  change dist a b * (1 - ((max K L : ℝ≥0) : ℝ)) ≤ ε
  nlinarith only [htri, hdist, hcomp, hmono]

/-- 17.7.2. A continuously differentiable map with invertible derivative is a local homeomorphism
with differentiable inverse at the image. -/
theorem inverse_function_theorem [CompleteSpace E] {f : E → F} {x : E}
    {A : E ≃L[ℝ] F} (h : ContDiffAt ℝ 1 f x) (hd : HasFDerivAt f (A : E →L[ℝ] F) x) :
    ∃ e : PartialHomeomorph E F, (e : E → F) = f ∧ x ∈ e.source ∧ f x ∈ e.target ∧
      HasFDerivAt e.symm (A.symm : F →L[ℝ] E) (f x) := by
  have hs := h.hasStrictFDerivAt' hd le_rfl
  exact ⟨hs.toPartialHomeomorph f, rfl, hs.mem_toPartialHomeomorph_source,
    hs.image_mem_toPartialHomeomorph_target, hs.to_localInverse.hasFDerivAt⟩

/-- Exercise 17.7.3. An everywhere invertible derivative makes a C¹ map open. -/
theorem open_map_of_invertible_derivatives [CompleteSpace E] {f : E → F}
    (h : ContDiff ℝ 1 f) (hd : ∀ x, ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x) :
    IsOpenMap f := by
  intro s hs
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨A, hA⟩ := hd x
  have hsx := h.contDiffAt.hasStrictFDerivAt' hA le_rfl
  rw [← hsx.map_nhds_eq_of_equiv]
  exact image_mem_map (hs.mem_nhds hx)

/-- The invertible block derivative used by the implicit function theorem. -/
noncomputable def implicitBlock (A : E →L[ℝ] G) (B : F ≃L[ℝ] G) : (E × F) ≃L[ℝ] (E × G) where
  toLinearEquiv :=
    { toFun := fun p => (p.1, A p.1 + B p.2)
      invFun := fun q => (q.1, B.symm (q.2 - A q.1))
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      map_add' := fun p q => by simp [Prod.add_def]; abel
      map_smul' := fun c p => by simp [smul_add] }
  continuous_toFun := by
    change Continuous (fun p : E × F => (p.1, A p.1 + B p.2))
    exact continuous_fst.prodMk ((A.continuous.comp continuous_fst).add
      (B.continuous.comp continuous_snd))
  continuous_invFun := by
    change Continuous (fun p : E × G => (p.1, B.symm (p.2 - A p.1)))
    exact continuous_fst.prodMk (B.symm.continuous.comp
      (continuous_snd.sub (A.continuous.comp continuous_fst)))

/-- 17.8.1. The level set near the point agrees with the graph of a function.
The derivative of the graph is the negative inverse partial derivative composed
with the first partial derivative. -/
theorem implicit_function_local_graph [CompleteSpace E] [CompleteSpace F]
    {f : E × F → G} {a : E × F} {A : E →L[ℝ] G} {B : F ≃L[ℝ] G}
    (h : ContDiffAt ℝ 1 f a)
    (hd : HasFDerivAt f ((A.comp (ContinuousLinearMap.fst ℝ E F)) +
      ((B : F →L[ℝ] G).comp (ContinuousLinearMap.snd ℝ E F))) a) :
    ∃ g : E → F, g a.1 = a.2 ∧
      HasFDerivAt g (-(B.symm : G →L[ℝ] F).comp A) a.1 ∧
      (∀ᶠ x in 𝓝 a.1, f (x, g x) = f a) ∧
      (∀ᶠ p in 𝓝 a, f p = f a ↔ p.2 = g p.1) := by
  let H : E × F → E × G := fun p => (p.1, f p)
  let L := implicitBlock A B
  have hH : ContDiffAt ℝ 1 H a := contDiff_fst.contDiffAt.prodMk h
  have hHd : HasFDerivAt H (L : (E × F) →L[ℝ] (E × G)) a :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := a)).prodMk hd
  have hHs := hH.hasStrictFDerivAt' hHd le_rfl
  let j := hHs.localInverse H L a
  let g : E → F := fun x => (j (x, f a)).2
  have hbase : g a.1 = a.2 := congrArg Prod.snd hHs.localInverse_apply_image
  have hslice : HasFDerivAt (fun x : E => (x, f a)) (ContinuousLinearMap.inl ℝ E G) a.1 :=
    (hasFDerivAt_id a.1).prodMk (hasFDerivAt_const (f a) a.1)
  have hj : HasFDerivAt j (L.symm : (E × G) →L[ℝ] (E × F)) (a.1, f a) :=
    hHs.to_localInverse.hasFDerivAt
  have hg := (hasFDerivAt_snd (𝕜 := ℝ) (p := j (a.1, f a))).comp a.1 (hj.comp a.1 hslice)
  have hg' : HasFDerivAt g (-(B.symm : G →L[ℝ] F).comp A) a.1 := by
    convert hg using 1
    ext x
    change -B.symm (A x) = B.symm (0 - A x)
    simp
  have hr : ∀ᶠ x in 𝓝 a.1, H (j (x, f a)) = (x, f a) :=
    hslice.continuousAt.tendsto.eventually hHs.eventually_right_inverse
  have hfiber : ∀ᶠ x in 𝓝 a.1, f (x, g x) = f a := by
    filter_upwards [hr] with x hx
    have hfirst : (j (x, f a)).1 = x := congrArg Prod.fst hx
    have hpair : j (x, f a) = (x, g x) := Prod.ext hfirst rfl
    exact hpair ▸ congrArg Prod.snd hx
  refine ⟨g, hbase, hg', hfiber, ?_⟩
  have hfst : Tendsto (Prod.fst : E × F → E) (𝓝 a) (𝓝 a.1) := continuous_fst.continuousAt
  filter_upwards [hHs.eventually_left_inverse, hfst.eventually hfiber] with p hp hv
  constructor
  · intro he
    have hpinv : j (p.1, f a) = p := by simpa [H, he] using hp
    exact (congrArg Prod.snd hpinv).symm
  · intro he
    simpa only [← he, Prod.mk.eta] using hv

/-- Exercise 17.1.4. Finite-dimensional linear maps are continuous and admit a positive bound. -/
theorem finite_dimensional_linear_bound [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] F) :
    Continuous T ∧ ∃ M > 0, ∀ x, ‖T x‖ ≤ M * ‖x‖ := by
  let L := T.toContinuousLinearMap
  exact ⟨L.continuous, ‖L‖ + 1, by positivity, fun x =>
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))⟩

/-- Exercise 17.3.4. An identically zero derivative on an open connected set forces constancy. -/
theorem zero_derivative_constant {s : Set E} {f : E → F} (hs : IsOpen s)
    (hc : IsPreconnected s) (hd : ∀ x ∈ s, HasFDerivAt f (0 : E →L[ℝ] F) x)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : f x = f y :=
  hs.is_const_of_fderiv_eq_zero hc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hx hy

/-- Exercise 17.4.5. Differentiating the length of a curve away from the zero vector. -/
theorem curve_length_derivative {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : ℝ → V} {v : V} {t : ℝ} (hf : HasDerivAt f v t) (h : f t ≠ 0) :
    HasDerivAt (fun x => ‖f x‖) (@inner ℝ V _ (f t) v / ‖f t‖) t := by
  have hn : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hs := hf.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  convert hs using 1
  field_simp; ring

/-- 17.7.1 and Exercise 17.7.2. An invertible linear map has a positive lower bound. -/
theorem invertible_linear_lower_bound (L : E ≃L[ℝ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖L x‖ := by
  let M := ‖(L.symm : F →L[ℝ] E)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M⁻¹, inv_pos.mpr hM, fun x => ?_⟩
  rw [← div_eq_inv_mul, div_le_iff₀ hM]
  calc
    ‖x‖ = ‖L.symm (L x)‖ := by rw [L.symm_apply_apply]
    _ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖L x‖ := (L.symm : F →L[ℝ] E).le_opNorm _
    _ ≤ ‖L x‖ * M := by
      rw [mul_comm ‖L x‖]
      exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)

omit [NormedSpace ℝ E] in
/-- 17.6.6. A half-Lipschitz perturbation of the identity is injective on the given ball
and its image contains the ball of half the radius. -/
theorem small_lipschitz_perturbation [CompleteSpace E] {r : ℝ} (hr : 0 < r)
    {g : E → E} (h0 : g 0 = 0)
    (hg : ∀ x ∈ Metric.ball (0 : E) r, ∀ y ∈ Metric.ball (0 : E) r,
      ‖g x - g y‖ ≤ ‖x - y‖ / 2) :
    InjOn (fun x => x + g x) (Metric.ball 0 r) ∧
      Metric.ball (0 : E) (r / 2) ⊆ (fun x => x + g x) '' Metric.ball 0 r := by
  constructor
  · intro x hx y hy he
    change x + g x = y + g y at he
    have hxy : x - y = g y - g x := by
      calc
        x - y = (x + g x) - (y + g y) + (g y - g x) := by abel
        _ = _ := by rw [he, sub_self, zero_add]
    have hn' : ‖x - y‖ = ‖g x - g y‖ := by rw [hxy, norm_sub_rev]
    have hle := hg x hx y hy
    rw [← hn'] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  · intro y hy
    have hy' : ‖y‖ < r / 2 := by simpa [Metric.mem_ball] using hy
    let ρ := ‖y‖ + r / 2
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hρr : ρ < r := by dsimp [ρ]; linarith
    have hyρ : ‖y‖ ≤ ρ / 2 := by dsimp [ρ]; linarith
    let C := Metric.closedBall (0 : E) ρ
    letI : Nonempty C := ⟨⟨0, by simpa [C] using hρ0⟩⟩
    letI : CompleteSpace C := Metric.isClosed_closedBall.completeSpace_coe
    have hC (x : C) : (x : E) ∈ Metric.ball (0 : E) r :=
      Metric.mem_ball.mpr ((Metric.mem_closedBall.mp x.property).trans_lt hρr)
    have hsmall (x : C) : ‖g x‖ ≤ ρ / 2 := by
      have hh := hg x (hC x) 0 (Metric.mem_ball_self hr)
      rw [h0, sub_zero, sub_zero] at hh
      have hnx : ‖(x : E)‖ ≤ ρ := by
        simpa only [dist_zero_right] using (Metric.mem_closedBall.mp x.property)
      exact hh.trans (div_le_div_of_nonneg_right hnx (by norm_num))
    let T : C → C := fun x => ⟨y - g x, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (norm_sub_le y (g x)).trans ((add_le_add hyρ (hsmall x)).trans_eq (by ring)))⟩
    have hT : ContractingWith (1 / 2 : ℝ≥0) T := by
      have hhalf : (1 / 2 : ℝ≥0) < 1 := by
        apply NNReal.coe_lt_coe.mp
        norm_num
      refine ⟨hhalf, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
      change dist (y - g x) (y - g z) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist (x : E) (z : E)
      rw [dist_eq_norm, dist_eq_norm,
        show y - g x - (y - g z) = g z - g x by abel, norm_sub_rev]
      simpa [div_eq_mul_inv, mul_comm] using hg x (hC x) z (hC z)
    let z := ContractingWith.fixedPoint T hT
    have hz : T z = z := hT.fixedPoint_isFixedPt
    have hz' : y - g z = (z : E) := congrArg Subtype.val hz
    exact ⟨z, hC z, (sub_eq_iff_eq_add.mp hz').symm⟩


/-- Exercise 17.6.1: a uniform derivative bound controls the Lipschitz
constant on a closed interval. -/
theorem derivative_bound_lipschitz_on_interval {a b : ℝ} {K : ℝ≥0} {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hK : ∀ x ∈ Icc a b, ‖d x‖₊ ≤ K) :
    LipschitzOnWith K f (Icc a b) :=
  (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd hK

/-- Exercise 17.6.2: a local Lipschitz bound controls the derivative
at every interior point of the interval. -/
theorem lipschitz_on_interval_derivative_bound {a b x : ℝ} {K : ℝ≥0}
    {f : ℝ → ℝ} (h : LipschitzOnWith K f (Icc a b)) (hx : x ∈ Ioo a b) :
    ‖deriv f x‖ ≤ K :=
  norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) h

/-- Exercise 17.6.4: half the absolute value is a strict contraction
even though it is not differentiable at zero. -/
theorem strict_contraction_nondifferentiable :
    ∃ f : ℝ → ℝ, ContractingWith (1 / 2 : ℝ≥0) f ∧ ¬ DifferentiableAt ℝ f 0 := by
  let f : ℝ → ℝ := fun x => |x| / 2
  refine ⟨f, ⟨(div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr (by norm_num),
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq]
    change abs (|x| / 2 - |y| / 2) ≤ ((1 / 2 : ℝ≥0) : ℝ) * |x - y|
    rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    linarith [abs_abs_sub_abs_le_abs_sub x y]
  · intro hd
    apply not_differentiableAt_abs_zero
    have hh := hd.const_mul (2 : ℝ)
    convert hh using 1
    ext x
    change |x| = 2 * (|x| / 2)
    ring


/-- The function in Exercise 17.3.3, using Lean's totalized division at the origin. -/
noncomputable def directionalCounterexample (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 3 / (p.1 ^ 2 + p.2 ^ 2)

/-- Exercise 17.3.3. The derivative of every line restriction at zero exists. -/
theorem directionalCounterexample_line (v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => directionalCounterexample (t • v))
      (directionalCounterexample v) 0 := by
  have he (t : ℝ) : directionalCounterexample (t • v) = t * directionalCounterexample v := by
    change (t * v.1) ^ 3 / ((t * v.1) ^ 2 + (t * v.2) ^ 2) =
      t * (v.1 ^ 3 / (v.1 ^ 2 + v.2 ^ 2))
    by_cases ht : t = 0
    · simp [ht]
    by_cases hv : v.1 ^ 2 + v.2 ^ 2 = 0
    · rw [show (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring]
      simp [hv]
    · rw [show (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring]
      field_simp [ht, hv]
      ring
  simpa only [he, id_eq, mul_comm, one_mul, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (directionalCounterexample v))

/-- Exercise 17.3.3. The line derivatives fail additivity, so there is no
Fréchet derivative at zero. -/
theorem directionalCounterexample_not_differentiable :
    ¬ DifferentiableAt ℝ directionalCounterexample (0 : ℝ × ℝ) := by
  intro hd
  let L := fderiv ℝ directionalCounterexample (0 : ℝ × ℝ)
  have he (v : ℝ × ℝ) : L v = directionalCounterexample v := by
    have hl := derivative_along_line hd.hasFDerivAt v
    exact (by simpa only [zero_add] using hl :
      HasDerivAt (fun t : ℝ => directionalCounterexample (t • v)) (L v) 0).unique
        (directionalCounterexample_line v)
  have ha := map_add L (1, 0) (0, 1)
  simp only [he] at ha
  norm_num [directionalCounterexample] at ha


/-- Exercise 17.6.1. A strictly subunit derivative gives strict distance
decrease between every pair of distinct points of the closed interval. -/
theorem derivative_lt_one_strict_distance_decrease {a b : ℝ} {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x)
    (hbound : ∀ x ∈ Ioo a b, |d x| < 1)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hne : x ≠ y) :
    dist (f x) (f y) < dist x y := by
  have ordered (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v) :
      dist (f u) (f v) < dist u v := by
    have hc₀ : ContinuousOn f (Icc a b) := fun z hz => (hd z hz).continuousWithinAt
    have hc := hc₀.mono (Icc_subset_Icc hu.1 hv.2)
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f d huv hc fun z hz =>
      (hd z ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩).hasDerivAt
        (Icc_mem_nhds (hu.1.trans_lt hz.1) (hz.2.trans_le hv.2))
    have hdz := hbound z ⟨hu.1.trans_lt hz.1, hz.2.trans_le hv.2⟩
    rw [he, abs_div, abs_of_pos (sub_pos.mpr huv), div_lt_iff₀ (sub_pos.mpr huv), one_mul] at hdz
    rwa [dist_comm u v, dist_comm (f u) (f v), Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr huv)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered x y hx hy h
  · simpa only [dist_comm] using ordered y x hy hx h

end AnalysisII.Chapter17

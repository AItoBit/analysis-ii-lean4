import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Topology.ContinuousMap.Weierstrass

open Filter Set
open scoped Topology BigOperators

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

end AnalysisII.Chapter14

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences

open Filter Set
open scoped Topology

namespace AnalysisII.Chapter12

variable {X : Type*} [MetricSpace X]

/-- §12.1. The epsilon characterization of convergence. -/
theorem tendsto_iff_eventually_dist {u : ℕ → X} {x : X} :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (u n) x < ε :=
  Metric.tendsto_atTop

/-- §12.2. An open set contains a ball about each of its points. -/
theorem open_iff_contains_ball {s : Set X} :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, Metric.ball x r ⊆ s :=
  Metric.isOpen_iff

/-- §12.3. Relative openness is characterized by an ambient open set. -/
theorem relative_open_iff (s : Set X) (t : Set s) :
    IsOpen t ↔ ∃ u : Set X, IsOpen u ∧ (Subtype.val ⁻¹' u : Set s) = t :=
  isOpen_induced_iff

/-- §12.4. A Cauchy sequence in a complete metric space converges. -/
theorem cauchy_converges [CompleteSpace X] {u : ℕ → X} (hu : CauchySeq u) :
    ∃ x : X, Tendsto u atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete hu

/-- §12.5. Every sequence in a compact metric set has a subsequence converging in the set. -/
theorem compact_subsequence {s : Set X} (hs : IsCompact s) {u : ℕ → X}
    (hu : ∀ n, u n ∈ s) :
    ∃ x ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  hs.isSeqCompact hu

/-- §12.5. Heine–Borel on the real line. -/
theorem real_compact_iff_closed_bounded (s : Set ℝ) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- §12.1. A sequence has at most one limit in a metric space. -/
theorem limit_unique {u : ℕ → X} {x y : X}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique hx hy

/-- §12.4. Subsequences preserve the limit. -/
theorem subsequence_preserves_limit {u : ℕ → X} {x : X} {φ : ℕ → ℕ}
    (hu : Tendsto u atTop (𝓝 x)) (hφ : StrictMono φ) :
    Tendsto (u ∘ φ) atTop (𝓝 x) :=
  hu.comp hφ.tendsto_atTop

/-- §12.5. The Euclidean-space form of Heine–Borel. -/
theorem euclidean_heine_borel (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

end AnalysisII.Chapter12

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

open Set

namespace AnalysisII.Chapter13

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- §13.1. The epsilon-delta condition at every point. -/
theorem continuous_iff_epsilon_delta {f : X → Y} :
    Continuous f ↔ ∀ x ε, 0 < ε → ∃ δ > 0, ∀ y, dist y x < δ → dist (f y) (f x) < ε :=
  Metric.continuous_iff

/-- §13.2. The product map formed from two continuous maps is continuous. -/
theorem continuous_pair {f : X → Y} {g : X → Z}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x, g x)) :=
  hf.prodMk hg

/-- §13.3. Continuous images of compact sets are compact. -/
theorem compact_image {s : Set X} {f : X → Y} (hs : IsCompact s) (hf : ContinuousOn f s) :
    IsCompact (f '' s) :=
  hs.image_of_continuousOn hf

/-- §13.3. Heine–Cantor on a compact subset of a metric space. -/
theorem uniform_continuity_on_compact {s : Set X} {f : X → Y}
    (hs : IsCompact s) (hf : ContinuousOn f s) :
    UniformContinuousOn f s :=
  hs.uniformContinuousOn_of_continuous hf

/-- §13.4. Continuous images of connected sets are connected. -/
theorem connected_image {s : Set X} {f : X → Y}
    (hs : IsConnected s) (hf : ContinuousOn f s) :
    IsConnected (f '' s) :=
  hs.image f hf

/-- §13.5. Continuity in terms of open inverse images. -/
theorem continuous_iff_open_preimages {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} : Continuous f ↔ ∀ s : Set B, IsOpen s → IsOpen (f ⁻¹' s) :=
  ⟨fun h s hs => h.isOpen_preimage s hs, fun h => ⟨h⟩⟩

end AnalysisII.Chapter13

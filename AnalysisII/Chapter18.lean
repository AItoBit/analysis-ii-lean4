import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Function MeasureTheory Set
open scoped ENNReal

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

end AnalysisII.Chapter18

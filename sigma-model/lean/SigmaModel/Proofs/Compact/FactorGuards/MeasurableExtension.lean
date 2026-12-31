module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable zero extension
Used for the chart-restricted integrals in CompactRegularFactorGuards (P2:L1876).
-/

public section

namespace SigmaModel.FactorGuards

theorem measurable_indicator_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {s : Set X} {f : X → Y} (hs : MeasurableSet s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  apply measurable_of_restrict_of_restrict_compl hs
  · have he : s.domRestrict (s.indicator f) = s.domRestrict f :=
      funext fun x => Set.indicator_of_mem x.property f
    rw [he]
    exact (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  · have he : sᶜ.domRestrict (s.indicator f) = fun _ => 0 :=
      funext fun x => Set.indicator_of_notMem x.property f
    rw [he]
    exact measurable_const

end SigmaModel.FactorGuards

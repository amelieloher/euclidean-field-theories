module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The finite fixed-side seed of the spatial bootstrap
(the proof of Lemma 8.11). -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations

/-- The spatial oscillation from the center, with supremum in the extended half-line. -/
@[expose] public noncomputable def spatialSup (r : ℝ) (h : Height) : ℝ≥0∞ :=
  ⨆ x : {x : Plane // ‖x‖ ≤ r},
    ENNReal.ofReal |smoothedHeight 1 h x - smoothedHeight 1 h 0|

/-- Countable testing for continuous random functions with values in the extended
half-line. -/
public theorem aemeasurable_sup_continuous {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SeparableSpace X] [Nonempty X] {P : Measure Ω}
    {f : Ω → X → ℝ≥0∞} (hm : ∀ x, Measurable (fun ω => f ω x))
    (hc : ∀ᵐ ω ∂P, Continuous (f ω)) : AEMeasurable (fun ω => ⨆ x, f ω x) P := by
  refine (Measurable.iSup fun n => hm (denseSeq X n)).aemeasurable.congr ?_
  filter_upwards [hc] with ω hω
  refine le_antisymm (iSup_le fun n => le_iSup (f ω) (denseSeq X n)) (iSup_le fun x => ?_)
  refine (denseRange_denseSeq X).induction_on x (isClosed_le hω continuous_const) ?_
  exact fun n => le_iSup (fun n => f ω (denseSeq X n)) n

public theorem aemeasurable_spatialSup {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Height} (hH : Measurable H) {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hp : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) {r : ℝ} (hr : 0 ≤ r) :
    AEMeasurable (fun ω => spatialSup r (H ω)) P := by
  let X := {x : Plane // ‖x‖ ≤ r}
  let : Nonempty X := ⟨⟨0, by simpa only [norm_zero] using hr⟩⟩
  let f (ω : Ω) (x : X) := ENNReal.ofReal |smoothedHeight 1 (H ω) x - smoothedHeight 1 (H ω) 0|
  change AEMeasurable (fun ω => ⨆ x : X, f ω x) P
  have hm (x : Plane) : Measurable (fun ω => smoothedHeight 1 (H ω) x) :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk hH).prodMk measurable_const)
  apply aemeasurable_sup_continuous (f := f)
    (fun x => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hm (x : Plane)).sub (hm 0))))
  filter_upwards [hp] with ω hω
  have hh := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hω
  have hc := (smoothedHeightCalculus (H ω) hh 1 one_pos).2.1.continuous
  exact ENNReal.continuous_ofReal.comp ((hc.comp continuous_subtype_val).sub continuous_const).abs

/-- On a fixed torus the periodized unit heat kernel bounds the spatial supremum
uniformly in the choice of the initial height. -/
public theorem spatial_seed {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : Height, IsPeriodic l h → ∀ r : ℝ, spatialSup r h ≤ ENNReal.ofReal B := by
  obtain ⟨C, c, _, hmix⟩ := smoothedHeightMixing l hl hlt
  refine ⟨max 1 (C * Real.exp (-c * 1)), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun h hp r => iSup_le fun x => ENNReal.ofReal_le_ofReal ?_⟩
  exact ((hmix 1 le_rfl h hp x 0).1).trans (le_max_right _ _)

end KPZ.BoundedInputProof

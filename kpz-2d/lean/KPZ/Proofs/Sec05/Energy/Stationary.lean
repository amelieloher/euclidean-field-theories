module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Stationarity of observables of the maximiser

The fixed-time expectations in Steps 2 and 4 of the proof of Proposition 5.10 are unchanged by
evolving the height. Anchoring a height at the origin gives a globally
shift-invariant observable for the stationary kernel.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Energy

public theorem maximiser_add_const {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {s : ℝ} (hs : 0 < s) {h : Height} (hh : IsPeriodic l h) (c : ℝ) :
    maximiser s (h + ContinuousMap.const Plane c : Height) 0 = maximiser s h 0 := by
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  have hp := Foundations.HeightHeat.average_pos hs h.continuous.measurable
    (fun z => (le_abs_self (h z)).trans (hC z)) 0
  have he : smoothedHeight s (h + ContinuousMap.const Plane c : Height) 0 =
      smoothedHeight s h 0 + c := by
    simp only [smoothedHeight, ContinuousMap.add_apply, ContinuousMap.const_apply, Real.exp_add,
      ← mul_assoc, integral_mul_const, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  unfold maximiser
  congr 1
  funext y
  rw [he]
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, add_sub_add_right_eq_sub]

public theorem measurable_pairDensity_maximiser (η : Mollifier) {l : ℝ≥0∞} (hl : 0 < l)
    {r : ℝ} (hr : 0 < r) :
    Measurable (fun p : ℝ × Height => pairDensity η l r (maximiser p.1 p.2 0)) := by
  let f (p : ℝ × Height) : (ℝ × Height) × (Plane × Plane) := (p, 0, 0)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have h := (Foundations.maximiserMeasurable.2.2.1 η r 1 l hr hl).comp hf
  simpa only [pairing_eq_strength_mul, one_mul, pairDensity, Function.comp_def, f] using h

public theorem measurable_maximiser_fixed (s : ℝ) :
    Measurable (fun h : Height => maximiser s h 0) := by
  let f (h : Height) : (ℝ × Height) × Plane := ((s, h), 0)
  have hf : Measurable f :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  have h := Foundations.maximiserMeasurable.2.1.comp hf
  simpa only [Function.comp_def, f] using h

public theorem lintegral_stationary_observable
    (hK : Foundations.StationaryKernel.Stmt) {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {t : ℝ} (ht : 0 ≤ t) {F : Height → ℝ≥0∞} (hF : Measurable F)
    (hconst : ∀ (h : Height), IsPeriodic l h → ∀ c : ℝ,
      F (h + ContinuousMap.const Plane c) = F h) :
    (∫⁻ h, ∫⁻ ω, F (flow η d v ξ 0 t h ω) ∂P ∂μ) = ∫⁻ h, F h ∂μ := by
  let anchor (h : Height) : Height := h + ContinuousMap.const Plane (-h 0)
  have ha : Measurable anchor := by
    unfold anchor
    fun_prop
  have hshift (h : Height) (c : ℝ) :
      anchor (h + ContinuousMap.const Plane c) = anchor h := by
    ext x
    simp only [anchor, ContinuousMap.add_apply, ContinuousMap.const_apply]
    ring
  let Φ (h : Height) := F (anchor h)
  have hΦ : Measurable Φ := hF.comp ha
  have he (h : Height) (hh : IsPeriodic l h) : Φ h = F h := hconst h hh _
  have hflow := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  calc
    _ = ∫⁻ h, ∫⁻ ω, Φ (flow η d v ξ 0 t h ω) ∂P ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      apply lintegral_congr_ae
      filter_upwards [hflow] with ω hω
      exact (he _ (hω h hh.1).1).symm
    _ = ∫⁻ h, Φ h ∂μ :=
      hK η d v l hd hv hdl hlt μ hμ Ω P ξ hξ 0 t ht Φ hΦ
        (fun h c => congrArg F (hshift h c))
    _ = _ := lintegral_congr_ae (hμ.2.1.mono fun h hh => he h hh.1)

end KPZ.Energy

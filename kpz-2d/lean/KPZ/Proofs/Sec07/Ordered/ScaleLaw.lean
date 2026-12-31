module

public import KPZ.Proofs.Sec07.Ordered.FlowLaws
public import KPZ.Proofs.Sec07.Ordered.ScaleGeometry
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsFutureLaw
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Flow.Stationary.Transport

/-! Identification of the stationary law and the two-time flow law after dilation. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ ν : Measure Height} {a : ℝ}

theorem ordered_scale_cutoff (ha : 0 < a) (hdl : ENNReal.ofReal d ≤ l) :
    ENNReal.ofReal (d / a) ≤ l / ENNReal.ofReal a := by
  rw [ENNReal.ofReal_div_of_pos ha]
  exact ENNReal.div_le_div_right hdl _

theorem ordered_scale_finite (ha : 0 < a) (hlt : l < ⊤) : l / ENNReal.ofReal a < ⊤ :=
  ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.2 ha).ne'

theorem ordered_scale_stationary (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (ha : 0 < a)
    (hμ : IsStationaryLaw η d v l μ) (hν : IsStationaryLaw η (d/a) v (l / ENNReal.ofReal a) ν) :
    MeasurePreserving (rescaleHeight a) μ ν := by
  have hscaled : IsStationaryLaw η (d/a) v (l / ENNReal.ofReal a) (μ.map (rescaleHeight a)) :=
    stationaryUnits η d v l hd hv hdl hlt μ hμ a ha
  obtain ⟨ρ, _, huniq⟩ := stationaryLaw η (d/a) v (l / ENNReal.ofReal a)
    (div_pos hd ha) hv (ordered_scale_cutoff ha hdl) (ordered_scale_finite ha hlt)
  exact ⟨ordered_rescale_measurable a, (huniq _ hscaled).trans (huniq ν hν).symm⟩

theorem ordered_scale_joint {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace (l / ENNReal.ofReal a) → Ω' → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (ha : 0 < a) (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise _ ξ' P')
    (hμ : IsStationaryLaw η d v l μ) (hν : IsStationaryLaw η (d/a) v (l / ENNReal.ofReal a) ν)
    (hS : MeasurePreserving (rescaleHeight a) μ ν) {t : ℝ} (ht : 0 ≤ t) :
    (μ.prod P).map (fun z : Height × Ω =>
      (rescaleHeight a z.1, rescaleHeight a (rightHeight η d v ξ (a^2*t) z))) =
      (ν.prod P').map (fun z : Height × Ω' => (z.1, rightHeight η (d/a) v ξ' t z)) := by
  let : IsProbabilityMeasure μ := hμ.1
  let : IsProbabilityMeasure ν := hν.1
  let L := l / ENNReal.ofReal a
  let S := rescaleHeight a
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨hsm, hsmap⟩ := (spaceTimeMaps l hl).2.2 a ha
  let ξa : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  have hξa : IsRegularWhiteNoise L ξa P :=
    (mapNoise_isWhiteNoise l L _ _ hsm (by positivity) hsmap Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have hXa : MeasurePreserving (S ∘ (Prod.fst : Height × Ω → Height)) (μ.prod P) ν :=
    hS.comp measurePreserving_fst
  have hper := hXa.quasiMeasurePreserving.ae (hν.2.1.mono fun _ h => h.1)
  have he := ordered_flow_law_at (η := η) (s := 0) (s' := 0) (div_pos hd ha) hv
    (ordered_scale_cutoff ha hdl) (ordered_scale_finite ha hlt)
    (product_noise hξa μ) (product_noise hξ' ν) ht hXa.measurable measurable_fst
    (hXa.map_eq.trans measurePreserving_fst.map_eq.symm) hper
    (image_start_indep hξa hS.measurable 0) (product_indep hξ' ν _)
  simp only [zero_add] at he
  refine (Measure.map_congr ?_).trans he
  have hr : 0 ≤ a ^ 2 * t := mul_nonneg (sq_nonneg _) ht
  have htr := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 (a ^ 2 * t) hr).2.2 a ha
  filter_upwards [ordered_periodic_start (P := P) hμ,
    measurePreserving_snd.quasiMeasurePreserving.ae htr] with z hz hω
  have hf := hω z.1 hz.1
  rw [zero_div, mul_comm (a ^ 2) t, mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')] at hf
  rw [mul_comm t (a ^ 2)] at hf
  exact congrArg (Prod.mk (S z.1)) hf.symm

end KPZ.OrderedProof

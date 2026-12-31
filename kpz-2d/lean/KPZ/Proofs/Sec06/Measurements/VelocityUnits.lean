module

public import KPZ.Proofs.Sec06.Measurements.Velocity
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Closed.FoundationsStationaryUnits
import KPZ.Proofs.Closed.MeanVelocityPartIdentity
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Group.Integral
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.CellDilation

/-! Quadratic scaling of the mean drift in Step 3 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations

/-- Dilation of a height to units of length a. -/
@[expose] public def dilateHeight (a : ℝ) (h : Height) : Height :=
  h.comp ⟨fun x => a • x, by fun_prop⟩

public theorem velocity_in_units {η : Mollifier} {d v a : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (ha : 0 < a) :
    let l' := l / ENNReal.ofReal a
    let μ' := μ.map (dilateHeight a)
    IsStationaryLaw η (d / a) v l' μ' ∧
      velocity η (d / a) v l' μ' = a ^ 2 * velocity η d v l μ := by
  intro l' μ'
  have hμ' : IsStationaryLaw η (d / a) v l' μ' :=
    stationaryUnits η d v l hd hv hdl hlt μ hμ a ha
  have hlt' : l' < ⊤ := ENNReal.div_lt_top hlt.ne (ENNReal.ofReal_pos.mpr ha).ne'
  have hdl' : ENNReal.ofReal (d / a) ≤ l' := by
    rw [ENNReal.ofReal_div_of_pos ha]
    exact ENNReal.div_le_div_right hdl _
  have hm : Measurable (dilateHeight a) := (ContinuousMap.continuous_precomp _).measurable
  let G (q : ℝ≥0∞) (h : Height) := cellMean q (fun x => ‖fderiv ℝ h x‖ ^ 2)
  have he (h : Height) : G l' (dilateHeight a h) = a ^ 2 * G l h := by
    have hdil (x : Plane) : ‖fderiv ℝ (dilateHeight a h) x‖ ^ 2 =
        a ^ 2 * ‖fderiv ℝ h (a • x)‖ ^ 2 := by
      change ‖fderiv ℝ (fun y : Plane => h (a • y)) x‖ ^ 2 = _
      rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
    simp only [G, hdil]
    change cellMean l' (fun x => a ^ 2 * ‖fderiv ℝ h (a • x)‖ ^ 2) = _
    have hh := KPZ.cellMean_dilate hlt ha (fun x => ‖fderiv ℝ h x‖ ^ 2)
    change cellMean l' _ = _ at hh
    simp only [cellMean, integral_const_mul] at hh ⊢
    rw [← mul_left_comm, hh]
  have hi : Integrable (G l') μ' :=
    (meanVelocity_partIdentity η (d/a) v l' (div_pos hd ha) hv hdl' hlt' μ' hμ' 1 one_pos).2.2.1
  have hI : (∫ h, G l' h ∂μ') = a ^ 2 * ∫ h, G l h ∂μ := by
    rw [show μ' = μ.map (dilateHeight a) from rfl, integral_map hm.aemeasurable hi.aestronglyMeasurable]
    simp_rw [he, integral_const_mul]
  have hp : pairPotential η (d/a) v 0 = a ^ 2 * pairPotential η d v 0 := by
    simp only [pairPotential, rescale, smul_zero]
    field_simp [hd.ne', ha.ne']
  refine ⟨hμ', ?_⟩
  change ((∫ h, G l' h ∂μ') - _) / 2 = a ^ 2 * (((∫ h, G l h ∂μ) - _) / 2)
  rw [hI, hp]
  ring

end KPZ.MeasurementExpansion

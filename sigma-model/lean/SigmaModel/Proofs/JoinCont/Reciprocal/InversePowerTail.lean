module

public import SigmaModel.Statements.JoinCont.LinearCut
public import SigmaModel.Proofs.Geom.Energy.Radial

/-! The inverse fourth-power tail in the plane, P2:L4141–4144. -/

public section

open MeasureTheory Set

namespace SigmaModel.JoinContInversePowerTail

private theorem radial_tail (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r * (r ^ 4)⁻¹) (Ici a) ∧
      (∫ r in Ici a, r * (r ^ 4)⁻¹) = 1 / (2 * a ^ 2) := by
  obtain ⟨hi, he⟩ := InsertionEnergyAux.quadratic_radial 0 a ha.le (by positivity)
  rw [integrableOn_Ici_iff_integrableOn_Ioi (by finiteness), integral_Ici_eq_integral_Ioi]
  simpa only [zero_pow two_ne_zero, add_zero, ← pow_mul, Nat.reduceMul, div_eq_mul_inv] using
    And.intro hi he

private theorem radial_indicator (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E2 => (Ici a).indicator (fun r => (r ^ 4)⁻¹) ‖x‖) ∧
      (∫ x : E2, (Ici a).indicator (fun r => (r ^ 4)⁻¹) ‖x‖) = Real.pi / a ^ 2 := by
  let f : ℝ → ℝ := (Ici a).indicator (fun r => (r ^ 4)⁻¹)
  let g : ℝ → ℝ := fun r => r * (r ^ 4)⁻¹
  change Integrable (fun x : E2 => f ‖x‖) ∧ (∫ x : E2, f ‖x‖) = _
  have hfg : (fun r => r * f r) = (Ici a).indicator g := by
    funext r
    by_cases hr : r ∈ Ici a <;> simp [f, g, hr]
  have hrestrict : ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Ici a) =
      (volume : Measure ℝ).restrict (Ici a) := by
    rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr]
    intro r hr
    exact ha.trans_le hr
  obtain ⟨hi, he⟩ := radial_tail a ha
  constructor
  · rw [InsertionEnergyAux.radial_integrable_iff, hfg]
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    show Integrable g ((volume : Measure ℝ).restrict (Ioi 0) |>.restrict (Ici a))
    rwa [hrestrict]
  · rw [InsertionEnergyAux.radial_integral, hfg, integral_indicator measurableSet_Ici,
      hrestrict, he]
    ring

end SigmaModel.JoinContInversePowerTail

namespace SigmaModel

open JoinContInversePowerTail in
/-- The translated planar inverse fourth-power tail. -/
theorem JoinContInversePowerTail.proof : JoinContInversePowerTail.Stmt := by
  intro z a ha
  let s := {x : E2 | a ≤ ‖x - z‖}
  let g := fun x : E2 => (‖x - z‖ ^ 4)⁻¹
  let f := fun x : E2 => (Ici a).indicator (fun r => (r ^ 4)⁻¹) ‖x‖
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).norm.measurable)
  have hfg : s.indicator g = fun x => f (x - z) := by
    funext x
    by_cases hx : a ≤ ‖x - z‖ <;> simp [s, f, g, hx]
  obtain ⟨hi, he⟩ := radial_indicator a ha
  change IntegrableOn g s ∧ (∫ x in s, g x) = _
  constructor
  · rw [← integrable_indicator_iff hs, hfg]
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure E2) (-z)).integrable_comp_of_integrable hi
  · rw [← integral_indicator hs, hfg, integral_sub_right_eq_self]
    exact he

end SigmaModel

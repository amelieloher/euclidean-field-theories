module

public import SigmaModel.Statements.Geom.Mobius
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The normalized half-space Poisson mass (C3, P2:L4101–4104).
-/

public section

open MeasureTheory Set Filter Topology

namespace SigmaModel

private theorem radial_mass (η : ℝ) (hη : 0 < η) :
    IntegrableOn (fun r : ℝ => r * (η ^ 2 / (η ^ 2 + r ^ 2) ^ 2)) (Ioi 0) ∧
    (∫ r in Ioi 0, r * (η ^ 2 / (η ^ 2 + r ^ 2) ^ 2)) = 1 / 2 := by
  let F : ℝ → ℝ := fun r => -(η ^ 2 / 2) / (η ^ 2 + r ^ 2)
  have hb (r : ℝ) : 0 < η ^ 2 + r ^ 2 := by positivity
  have hc : Continuous F := continuous_const.div (by fun_prop) (fun r => (hb r).ne')
  have hd (r : ℝ) : HasDerivAt F (r * (η ^ 2 / (η ^ 2 + r ^ 2) ^ 2)) r := by
    have h := (hasDerivAt_const r (-(η ^ 2 / 2))).div
      ((hasDerivAt_id r |>.pow 2).const_add (η ^ 2)) (hb r).ne'
    convert h using 1
    · rfl
    · simp [id]; ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => η ^ 2 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have H := (tendsto_inv_atTop_zero.comp h).const_mul (-(η ^ 2 / 2))
    rw [mul_zero] at H
    convert H using 1
    funext r
    exact div_eq_mul_inv _ _
  have hi := integrableOn_Ioi_deriv_of_nonneg (a := 0)
    hc.continuousAt.continuousWithinAt (fun r _ => hd r)
    (fun r hr => by have := mem_Ioi.mp hr; positivity) ht
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    hc.continuousAt.continuousWithinAt (fun r _ => hd r) hi ht]
  simp [F]
  field_simp

theorem HalfSpacePoissonMass.proof : HalfSpacePoissonMass.Stmt := by
  intro y η hη
  let f : ℝ → ℝ := fun r => η ^ 2 / (η ^ 2 + r ^ 2) ^ 2
  have hn : Module.finrank ℝ E2 = 2 := by simp [E2, EuclideanSpace]
  obtain ⟨hi, he⟩ := radial_mass η hη
  have hg : Integrable (fun z : E2 => f ‖z‖) := by
    rw [integrable_fun_norm_addHaar volume]
    simpa [hn, f] using hi
  have hv : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp [Real.sq_sqrt Real.pi_pos.le, Real.Gamma_add_one, Real.pi_pos.le]
  refine ⟨hg.comp_sub_right y, ?_⟩
  change (∫ z : E2, f ‖z - y‖) = Real.pi
  rw [integral_sub_right_eq_self (fun z : E2 => f ‖z‖) y,
    integral_fun_norm_addHaar volume f, hn, hv]
  simp [f, he]
  ring

end SigmaModel

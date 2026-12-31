module

public import Phi44.Defs.P1b.Dynamics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The four-dimensional Green kernel from the heat kernel

The Gaussian free-field covariance in paper lines 155 and 206 uses the
kernel 1/(4π²|x|²). Its heat representation supplies the physical-space
kernel for comparing that covariance with the Fourier formula at line 5005.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- Away from the diagonal the four-dimensional heat kernel is
integrable in positive time, with integral equal to the Green kernel. -/
public theorem ou_continuum_heat_green {d : ℝ} (hd : 0 < d) :
    let k := fun s : ℝ => Real.exp (-(d ^ 2 / (4 * s))) / (4 * Real.pi * s) ^ 2
    IntegrableOn k (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), k s) = (4 * Real.pi ^ 2 * d ^ 2)⁻¹ := by
  intro k
  let c := d ^ 2 / 4
  let B := (4 * Real.pi ^ 2 * d ^ 2)⁻¹
  let G := fun t : ℝ => B * expNegInvGlue (t / c)
  have hc : 0 < c := by unfold c; positivity
  have hC : Continuous G :=
    (expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_id.div_const c) |>.const_mul B
  have hG₀ : G 0 = 0 := by simp [G]
  have hEq {t : ℝ} (ht : 0 < t) : G t = B * Real.exp (-c * t⁻¹) := by
    rw [show G t = B * expNegInvGlue (t / c) from rfl, expNegInvGlue,
      ite_eq_right (not_le_of_gt (div_pos ht hc)), inv_div, div_eq_mul_inv, neg_mul]
  have hDeriv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt G (k t) t := by
    have hh := (((hasDerivAt_inv ht.ne').const_mul (-c)).exp).const_mul B
    have he : (fun s => B * Real.exp (-c * s⁻¹)) =ᶠ[𝓝 t] G := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hEq hs).symm
    convert hh.congr_of_eventuallyEq he.symm using 1
    dsimp only [k, B, c]
    rw [show -(d ^ 2 / (4 * t)) = -(d ^ 2 / 4) * t⁻¹ by
      field_simp [ht.ne']]
    field_simp [Real.pi_ne_zero, hd.ne', ht.ne']
  have hLim : Tendsto G atTop (𝓝 B) := by
    have hx := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-c)
    have hExp := ((Real.continuous_exp.continuousAt.tendsto.comp hx).const_mul B)
    have h := hExp.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht => (hEq ht).symm)
    simpa only [mul_zero, Real.exp_zero, mul_one, Function.comp_def] using h
  have hPos (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : 0 ≤ k t := by unfold k; positivity
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hC.continuousWithinAt hDeriv hPos hLim,
    (integral_Ioi_of_hasDerivAt_of_nonneg hC.continuousWithinAt hDeriv hPos hLim).trans
      (by rw [hG₀, sub_zero])⟩

end Phi44.Proofs

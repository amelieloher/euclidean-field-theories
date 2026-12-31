module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.LimitHeights.Confinement
import KPZ.Proofs.Sec11.LimitHeights.Removal
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The centred, rescaled deletion identity (11.11) at a fixed endpoint. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

@[expose] def lag (u : ℝ) : ℝ := u - B.T⁻¹

theorem scaled_deletion (hw : 1 ≤ Cw) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : StationaryScale η Cw) (s t : ℝ),
      0 < B.T → B.T * s + 2 ≤ B.T * t → ∀ y : Plane,
      ∃ L : B.Ω → ℝ,
        (∀ z : ℝ, 0 ≤ z → B.P {ω | z < |L ω|} ≤ ENNReal.ofReal (C * Real.exp (-z))) ∧
        ∀ᵐ ω ∂B.P,
          let A := B.size η B.T
          let r := B.radius η
          let f := fun x => Real.exp (A * objective B (lag B s) s t ω y x)
          Integrable f → 0 < (∫ x, f x) →
            B.heightSlice (lag B t) ω y =
              L ω / A + Real.log (r ^ 2 * ∫ x, f x) / A := by
  obtain ⟨C, hC, h⟩ := physical_deletion (η := η) hw
  refine ⟨C, hC, ?_⟩
  intro B s t hT ht y
  let R := B.radius η
  let A := B.size η B.T
  let γ := velocity η B.d B.v B.Pp B.ξp
  obtain ⟨L, hL, heq⟩ := h B (B.T * s) (B.T * t) ht (R • y)
  refine ⟨L, hL, ?_⟩
  have hR : 0 < R := radius_pos B hT
  have hA : 0 < A := size_pos B _
  have hlam (u : ℝ) : B.T * lag B u = B.T * u - 1 := by
    unfold lag
    rw [mul_sub, mul_inv_cancel₀ hT.ne']
  filter_upwards [heq, KPZ.stationaryScale_heightSlice_apply_ae B (lag B s),
    KPZ.stationaryScale_heightSlice_apply_ae B (lag B t)] with ω he hs ht'
  dsimp only
  intro hf hp
  let f := fun x => Real.exp (A * objective B (lag B s) s t ω y x)
  let c := smoothedHeight 1 (B.H 0 ω) 0 + γ * (B.T * t - 1)
  have heval (x : Plane) :
      Real.exp (smoothedHeight 1 (B.H (B.T * s - 1) ω) x +
        freeHeight η B.d B.v B.ξ (B.T * s) (B.T * t) x (R • y) ω) =
      Real.exp c * f (R⁻¹ • x) := by
    change _ = Real.exp c * Real.exp (A * (B.heightSlice (lag B s) ω (R⁻¹ • x) +
      B.landscape η s t (R⁻¹ • x) y ω))
    rw [hs, hlam, KernelScale.landscape, smul_smul,
      show B.radius η * R⁻¹ = 1 from mul_inv_cancel₀ hR.ne', one_smul,
      ← Real.exp_add]
    congr 1
    change _ = c + A * ((_ - _ - γ * (B.T * s - 1)) / A + (_ - γ * (B.T * (t - s))) / A)
    dsimp only [c]
    field_simp [show A ≠ 0 from hA.ne']
    ring
  have hi : Integrable (fun x => Real.exp c * f (R⁻¹ • x)) :=
    ((integrable_comp_smul_iff volume f (inv_ne_zero hR.ne')).mpr hf).const_mul _
  have hmul : (∫ x, Real.exp c * f (R⁻¹ • x)) = Real.exp c * (R ^ 2 * ∫ x, f x) := by
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hR.le,
      show Module.finrank ℝ Plane = 2 by simp [Plane], smul_eq_mul]
  simp_rw [heval] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
    hmul, ENNReal.toReal_ofReal (by positivity), Real.log_mul (Real.exp_ne_zero _)
      (mul_pos (pow_pos hR _) hp).ne', Real.log_exp] at he
  rw [ht' y, hlam, he]
  change ((L ω + (c + _)) - _ - γ * (B.T * t - 1)) / A = _
  dsimp only [c]
  ring

end KPZ.LimitHeights

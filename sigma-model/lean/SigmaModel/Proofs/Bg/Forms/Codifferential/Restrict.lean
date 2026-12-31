module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
`SmoothFormRestrict`: exterior differentiation on the spin space depends on
the restriction (L228–L231, L5735).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc Codifferential

private theorem areaLaw_zero {ι : Type*} [Fintype ι] {n : ℕ} :
    expLaw (fun _ : ι → Amb n => (0 : ℝ)) = productUnif ι n := by
  simp [expLaw]

private theorem productUnif_openPos {ι : Type*} [Fintype ι] {n : ℕ} :
    (productUnif ι n).IsOpenPosMeasure := by
  have : (sphUnif n).IsOpenPosMeasure := by
    unfold sphUnif SigmaModel.normalize
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
  exact Measure.pi.isOpenPosMeasure _

theorem SmoothFormRestrict.proof : SmoothFormRestrict.Stmt := by
  intro 𝕜 _ ι _ n p w a b hab
  let U : (ι → Amb n) → ℝ := fun _ => 0
  let ν := expLaw U
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := contDiff_const
  let := finite_expLaw hU.continuous
  obtain ⟨_, had, hag⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  obtain ⟨_, hbd, hbg⟩ := (SmoothFormClass.proof 𝕜 ι n p b w).2.2 ν
  let X := cls ν (a.ext w)
  let Y := cls ν (b.ext w)
  have hpair (c : Smooth 𝕜 ι n (p + 1)) : ⟪cls ν c.val, X⟫_𝕜 = ⟪cls ν c.val, Y⟫_𝕜 := by
    have h := (SmoothFormCodiff.proof 𝕜 ι n p U hU w c).2
    have ha := h _ hag
    have hb := h _ hbg
    change ⟪_, cls ν a.val⟫_𝕜 = _ at ha
    change ⟪_, cls ν b.val⟫_𝕜 = _ at hb
    rw [hab] at ha
    exact ha.symm.trans hb
  have hX : ⟪X, X⟫_𝕜 = ⟪X, Y⟫_𝕜 := by
    simpa only [Smooth.val_d] using hpair (a.d w)
  have hY : ⟪Y, X⟫_𝕜 = ⟪Y, Y⟫_𝕜 := by
    simpa only [Smooth.val_d] using hpair (b.d w)
  have he : X = Y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    simp only [inner_sub_left, inner_sub_right, hX, hY, sub_self]
  have hae : a.ext w =ᵐ[ν] b.ext w := by
    change IsClass X (a.ext w) at had
    change IsClass Y (b.ext w) at hbd
    rw [he] at had
    filter_upwards [had.symm.trans hbd] with q hq
    funext I
    have h := congrArg (fun v : Arr 𝕜 ι n (p + 1) => v I) hq
    change (↑(Real.sqrt ↑(p + 1).factorial)⁻¹ : 𝕜) * a.ext w q I =
      (↑(Real.sqrt ↑(p + 1).factorial)⁻¹ : 𝕜) * b.ext w q I at h
    exact mul_left_cancel₀ (RCLike.ofReal_ne_zero.mpr (inv_ne_zero
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne')) h
  have : ν.IsOpenPosMeasure := by
    change (expLaw (fun _ : ι → Amb n => (0 : ℝ))).IsOpenPosMeasure
    rw [areaLaw_zero]
    exact productUnif_openPos
  apply Measure.eq_of_ae_eq hae
  · rw [← Smooth.val_d]
    exact (SmoothFormClass.proof 𝕜 ι n (p + 1) (a.d w) w).2.1
  · rw [← Smooth.val_d]
    exact (SmoothFormClass.proof 𝕜 ι n (p + 1) (b.d w) w).2.1

end SigmaModel.Bg


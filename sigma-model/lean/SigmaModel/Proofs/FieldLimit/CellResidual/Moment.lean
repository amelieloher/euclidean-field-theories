module

public import SigmaModel.Proofs.Bg.Lp.Tools.LpTools
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Moment and stiffness arithmetic for FieldLiftCellResidual, L8021–L8023. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldCellResidual

/-- A measurable square majorant in L^(p/2) bounds the L^p norm. -/
theorem norm_of_square_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (f g : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ᵐ ω ∂μ, f ω ^ 2 ≤ g ω)
    (hg : eLpNorm g (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal M) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  have h := eLpNorm_norm_rpow f hf (by norm_num : 0 < (2 : ℝ))
    (p := ENNReal.ofReal (p / 2))
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p / 2),
    div_mul_cancel₀ _ (by norm_num)] at h
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ENNReal.rpow_two] at h
  have hs : eLpNorm (fun x => f x ^ 2) (ENNReal.ofReal (p / 2)) μ ≤ ENNReal.ofReal M :=
    (eLpNorm_mono_ae_real (hf.pow 2) (hfg.mono fun x hx => by
      change ‖f x ^ 2‖ ≤ g x
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)).trans hg
  rw [h] at hs
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hM]
  exact hs

/-- A sum of three nonnegative weighted error majorants, with a common
moment order at least one. -/
theorem sum_error_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p A B C : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (f g h : Ω → ℝ)
    (hf : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A)
    (hg : eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B)
    (hh : eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun ω => 2 * f ω + 16 * g ω + 18 * h ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * A + 16 * B + 18 * C) := by
  change eLpNorm ((2 : ℝ) • f + (16 : ℝ) • g + (18 : ℝ) • h) _ _ ≤ _
  have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  refine (eLpNorm_add_le hp').trans ?_
  refine (add_le_add (eLpNorm_add_le (μ := μ) (f := (2 : ℝ) • f) (g := (16 : ℝ) • g) hp')
    (le_refl (eLpNorm ((18 : ℝ) • h) (ENNReal.ofReal p) μ))).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul, eLpNorm_const_smul,
    Real.enorm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    Real.enorm_of_nonneg (by norm_num : 0 ≤ (16 : ℝ)),
    Real.enorm_of_nonneg (by norm_num : 0 ≤ (18 : ℝ))]
  calc
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal A + ENNReal.ofReal 16 * ENNReal.ofReal B +
        ENNReal.ofReal 18 * ENNReal.ofReal C := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (16 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (18 : ℝ)),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The square root of the combined residual and chord budget has the claimed
stiffness decay, uniformly in the discrepancy constant. -/
theorem residual_rate (b D C : ℝ) (hb : 1 ≤ b) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    let δ := D * b ^ (-(1 / 3 : ℝ))
    Real.sqrt (2 * (C * δ) + 16 * (D / Real.sqrt b) + 18 * δ) ≤
      (2 * C + 35) * (1 + D) * b ^ (-(1 / 6 : ℝ)) := by
  intro δ
  have hb' : 0 < b := by linarith
  have hε : 0 < b ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hb' _
  have hε2 : (b ^ (-(1 / 6 : ℝ))) ^ 2 = b ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hb'.le]
    congr 1
    norm_num
  have hD' : D / Real.sqrt b ≤ δ := by
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hb'.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb (by norm_num)) hD
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, hε2]
  have h1 : D ≤ (1 + D) ^ 2 := by nlinarith [sq_nonneg D]
  have h2 : 2 * C + 34 ≤ (2 * C + 35) ^ 2 := by nlinarith [sq_nonneg C]
  have h3 := mul_le_mul h2 h1 hD (by positivity : 0 ≤ (2 * C + 35) ^ 2)
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hb'.le (-(1 / 3 : ℝ)))
  dsimp [δ] at hD' ⊢
  linarith only [h4, hD']

end SigmaModel.FieldCellResidual

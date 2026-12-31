module

public import SigmaModel.Proofs.Mob.RadialReduction.RadialApproximation

/-! L5188–L5191. Scale the reference estimate and bound the Taylor remainder. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory
open scoped ENNReal NNReal

theorem scale_reference_lp {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} {f v : Ω → E}
    {Z Z' C : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') (hC : 0 ≤ C)
    (hratio : Z'/Z ≤ 2)
    (h : SpinLpLe μ p (fun q => Z'⁻¹ • f q-Z'⁻¹ • v q) C) :
    SpinLpLe μ p (fun q => ‖Z⁻¹ • f q-Z⁻¹ • v q‖) (2*C) := by
  have he : Z'/Z*Z'⁻¹ = Z⁻¹ := by field_simp
  have hscale : SpinLpLe μ p
      (fun q => (Z'/Z) • (Z'⁻¹ • f q-Z'⁻¹ • v q)) (2*C) := by
    refine ⟨h.1.const_smul _,?_⟩
    change eLpNorm ((Z'/Z) • (fun q => Z'⁻¹ • f q-Z'⁻¹ • v q)) (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (div_nonneg hZ'.le hZ.le)]
    refine (mul_le_mul_right h.2 _).trans ?_
    rw [← ENNReal.ofReal_mul (div_nonneg hZ'.le hZ.le)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hratio hC)
  simpa only [smul_sub,smul_smul,he] using SpinGrouped.lp_norm hscale

theorem radial_error_budget {M b C K D E : ℝ} (hb : 1 ≤ b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (r : ℕ) (hr : M+1 ≤ ((r+1:ℕ):ℝ)) :
    C*(D/b)^(r+1)+K*(E*b^(-M-3)) ≤ (C*D^(r+1)+K*E)*b^(-M-1) := by
  have hb₀ := zero_lt_one.trans_le hb
  have hpow : (D/b)^(r+1) ≤ D^(r+1)*b^(-M-1) := by
    rw [div_pow,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast,← Real.rpow_neg hb₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hb (by push_cast at *; linarith)
  calc
    _ ≤ C*(D^(r+1)*b^(-M-1))+K*(E*b^(-M-1)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hpow hC)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) hE) hK
    _ = _ := by ring

end SigmaModel.MobRadialReduction

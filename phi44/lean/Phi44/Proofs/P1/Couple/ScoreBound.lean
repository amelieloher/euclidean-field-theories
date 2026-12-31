module

public import Phi44.Defs.S8b.Waves
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# The projected-generator bound from the two parts of (S4)

Minkowski's inequality for the wave and its Wick-cube correction, as
used in Step 2 of Theorem C, paper line 3318.
-/

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Phi44.Proofs

variable {N : ℕ}
variable {μ : Measure (TorusField N)} {Y F W : TorusField N → ℂ}

private theorem conj_memLp (hY : MemLp Y 2 μ) : MemLp (fun z => conj (Y z)) 2 μ :=
  hY.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (.of_forall fun z => (Complex.norm_conj (Y z)).symm)

private theorem perp_memLp (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ) :
    MemLp (perpPart μ Y F) 2 μ := hF.sub (hY.const_mul _)

private theorem perp_add_smul (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hW : MemLp W 2 μ) (a : ℂ) :
    perpPart μ Y (F + a • W) = perpPart μ Y F + a • perpPart μ Y W := by
  have hFY : Integrable (fun z => conj (Y z) * F z) μ := (conj_memLp hY).integrable_mul hF
  have hWY : Integrable (fun z => a * (conj (Y z) * W z)) μ :=
    ((conj_memLp hY).integrable_mul hW).const_mul a
  have hinner : l2Inner μ Y (F + a • W) = l2Inner μ Y F + a * l2Inner μ Y W := by
    unfold l2Inner
    have he (z : TorusField N) : conj (Y z) * (F + a • W) z =
        conj (Y z) * F z + a * (conj (Y z) * W z) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    calc
      _ = ∫ z, conj (Y z) * F z + a * (conj (Y z) * W z) ∂μ :=
        integral_congr_ae (.of_forall he)
      _ = _ := by rw [integral_add hFY hWY, integral_const_mul]
  funext z
  simp only [perpPart, hinner, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc]
  ring

private theorem eLpNorm_two_eq {f : TorusField N → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = sqNorm μ f ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, sqNorm]

private theorem eLpNorm_two_le_of_sqNorm_le {f : TorusField N → ℂ} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (h : sqNorm μ f ≤ ENNReal.ofReal (C ^ 2)) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  rw [eLpNorm_two_eq hf, ← Real.sqrt_sq hC, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- A bound on the projected Wick-corrected score and a bound on the projected
Wick cube imply the needed bound on the projected score itself. -/
public theorem coupling_projected_score_bound (hY : MemLp Y 2 μ) (hF : MemLp F 2 μ)
    (hW : MemLp W 2 μ) (a : ℂ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMix : sqNorm μ (perpPart μ Y (F + a • W)) ≤ ENNReal.ofReal (A ^ 2))
    (hWick : sqNorm μ (perpPart μ Y W) ≤ ENNReal.ofReal (B ^ 2)) :
    eLpNorm (perpPart μ Y F) 2 μ ≤ ENNReal.ofReal A + ‖a‖ₑ * ENNReal.ofReal B := by
  have hMixLp := perp_memLp hY (hF.add (hW.const_smul a))
  have hWLp := perp_memLp hY hW
  have hmix := eLpNorm_two_le_of_sqNorm_le hMixLp.aestronglyMeasurable hA hMix
  have hwick := eLpNorm_two_le_of_sqNorm_le hWLp.aestronglyMeasurable hB hWick
  have he : perpPart μ Y F = perpPart μ Y (F + a • W) + (-a) • perpPart μ Y W := by
    rw [perp_add_smul hY hF hW, neg_smul]
    abel
  rw [he]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [eLpNorm_const_smul, enorm_neg]
  exact add_le_add hmix (mul_le_mul' le_rfl hwick)

end Phi44.Proofs

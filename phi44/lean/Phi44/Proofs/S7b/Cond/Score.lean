module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The Gibbs score has mean zero, as used in Proposition 7.9 at paper line 1277. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem cond_score_linear_growth {W : (X → ℝ) → ℝ}
    (hW : HasBoundedHigherDerivs W) (x : X) :
    ∃ B ≥ 0, ∀ z, ‖sitePartial x W z‖ ≤ B * ‖z‖ + ‖sitePartial x W 0‖ := by
  obtain ⟨B, hB⟩ := hW.bounded 2 (by decide)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  have hs : ContDiff ℝ 1 (sitePartial x W) :=
    HsBl.partial_contDiff hW.contDiff (by simp) x
  have hb (z : X → ℝ) : ‖fderiv ℝ (sitePartial x W) z‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB₀
    intro v
    have hd := (hW.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z
    have he : fderiv ℝ (sitePartial x W) z v = iteratedFDeriv ℝ 2 W z ![v, Pi.single x 1] := by
      rw [iteratedFDeriv_two_apply]
      change fderiv ℝ (fun w => fderiv ℝ W w (Pi.single x 1)) z v = _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have hn : ‖(Pi.single x 1 : X → ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro i
      by_cases h : i = x <;> simp [h]
    rw [he]
    refine ((iteratedFDeriv ℝ 2 W z).le_opNorm _).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 W z‖ * (‖v‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) (norm_nonneg _)
      _ ≤ B * ‖v‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  refine ⟨B, hB₀, fun z => ?_⟩
  have h := (convex_univ (𝕜 := ℝ) (E := X → ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hs.differentiable (by norm_num) z) (fun z _ => hb z)
    (Set.mem_univ (0 : X → ℝ)) (Set.mem_univ z)
  rw [sub_zero] at h
  calc
    ‖sitePartial x W z‖ = ‖(sitePartial x W z - sitePartial x W 0) + sitePartial x W 0‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left h _)

/-- Apply Lebesgue integration by parts to the Gibbs density in a coordinate.
The exponential moments and the Hessian bound give absolute integrability. -/
public theorem cond_score_zero {W : (X → ℝ) → ℝ} (hW : HasBoundedHigherDerivs W)
    (hD : HasGibbsDensity W) (hExp : Integrable (fun z => Real.exp ‖z‖) (gibbsLaw W))
    (x : X) :
    Integrable (sitePartial x W) (gibbsLaw W) ∧ ∫ z, sitePartial x W z ∂gibbsLaw W = 0 := by
  obtain ⟨B, hB, h⟩ := cond_score_linear_growth hW x
  have hi : Integrable (sitePartial x W) (gibbsLaw W) := by
    apply (hExp.const_mul (B + ‖sitePartial x W 0‖)).mono'
      (HsBl.partial_measurable W x).aestronglyMeasurable
    refine ae_of_all _ fun z => (h z).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((Real.add_one_le_exp _).trans'
      (le_add_of_nonneg_right zero_le_one)) hB)
      (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _)))
  refine ⟨hi, ?_⟩
  let g (z : X → ℝ) := Real.exp (-W z)
  have hW₁ : ContDiff ℝ 1 W := hW.contDiff.of_le (by simp)
  have hg (z : X → ℝ) : sitePartial x g z = -(g z * sitePartial x W z) := by
    have hd := (hW₁.differentiable (by norm_num) z).hasFDerivAt.neg.exp
    have he : fderiv ℝ g z = Real.exp (-W z) • -fderiv ℝ W z := hd.fderiv
    rw [sitePartial, he]
    simp only [g, sitePartial, smul_apply, smul_eq_mul, neg_apply]
    ring
  have hip : Integrable (fun z => g z * sitePartial x W z) := by
    rw [gibbsLaw, integrable_tilted_iff hD.1] at hi
    exact hi
  have hd : Integrable (sitePartial x g) := by
    have hfun : sitePartial x g = -(fun z => g z * sitePartial x W z) := funext hg
    rw [hfun]
    exact hip.neg
  have he : (∫ z, sitePartial x g z) = 0 := by
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : X → ℝ => (1 : ℝ)) (g := g) (v := Pi.single x 1)
      (by simp) (by simp only [one_mul]; exact hd) (by simpa only [one_mul] using hD.1)
      (fun z _ => differentiableAt_const _) (fun z _ => hW₁.neg.exp.differentiable (by norm_num) z)
    simpa [sitePartial] using hh
  simp_rw [hg, integral_neg, neg_eq_zero] at he
  rw [gibbsLaw, integral_tilted]
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [integral_const_mul, he, mul_zero]

end Phi44.Proofs

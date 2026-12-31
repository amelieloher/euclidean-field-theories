module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The squared-score identity in the constant direction, paper line 2826. -/

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The second directional derivative of a torus energy. -/
@[expose] public noncomputable def twoMassesCurvature (H : TorusField N → ℝ)
    (e z : TorusField N) : ℝ := iteratedFDeriv ℝ 2 H z ![e, e]

private theorem score_deriv {H : TorusField N → ℝ} (hH : ContDiff ℝ 2 H) (e z : TorusField N) :
    fderiv ℝ (fun y => fderiv ℝ H y e) z =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ H) z) := by
  exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt).fderiv

/-- The bounded Hessian controls the derivative of the score. -/
public theorem twoMasses_curvature_eq_fderiv {H : TorusField N → ℝ} (hH : ContDiff ℝ 2 H)
    (e z : TorusField N) :
    twoMassesCurvature H e z = fderiv ℝ (fun y => fderiv ℝ H y e) z e := by
  rw [twoMassesCurvature, iteratedFDeriv_two_apply, score_deriv hH]
  rfl

/-- Integration by parts against the normalised density, with the finite
second moment and bounded Hessian providing the integrability of the score. -/
public theorem twoMasses_score_identity {H : TorusField N → ℝ} (hH : ContDiff ℝ 2 H)
    (hD : HasGibbsDensity H) (h₂ : MemLp id 2 (gibbsLaw H))
    {C : ℝ} (hC : ∀ z, ‖iteratedFDeriv ℝ 2 H z‖ ≤ C) (e : TorusField N) :
    ∫ z, twoMassesCurvature H e z ∂gibbsLaw H = ∫ z, (fderiv ℝ H z e) ^ 2 ∂gibbsLaw H := by
  let μ := gibbsLaw H
  let V : TorusField N → ℝ := fun z => fderiv ℝ H z e
  let ρ : TorusField N → ℝ := fun z => Real.exp (-H z)
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have hV : ContDiff ℝ 1 V := (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp
    (hH.fderiv_right (by norm_num))
  have hρ : Differentiable ℝ ρ := ((hH.differentiable (by norm_num)).neg).exp
  have he (z : TorusField N) : ‖fderiv ℝ V z‖ ≤ ‖ContinuousLinearMap.apply ℝ ℝ e‖ * C := by
    rw [score_deriv hH]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (by
        have heq := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := H) (x := z) (n := 1)
        rw [norm_iteratedFDeriv_one] at heq
        exact heq.le.trans (hC z)) (norm_nonneg _))
  have hbound (z : TorusField N) : ‖V z‖ ≤
      ‖V 0‖ + (‖ContinuousLinearMap.apply ℝ ℝ e‖ * C) * ‖z‖ := by
    have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := V)
      (fun z _ => hV.differentiable one_ne_zero z) (fun z _ => he z)
      (Set.mem_univ (0 : TorusField N)) (Set.mem_univ z)
    rw [sub_zero] at hh
    calc
      ‖V z‖ = ‖V 0 + (V z - V 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖V 0‖ + ‖V z - V 0‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hh _
  have hVLp : MemLp V 2 μ :=
    ((memLp_const ‖V 0‖).add (h₂.norm.const_mul (‖ContinuousLinearMap.apply ℝ ℝ e‖ * C))).mono'
      hV.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hfcont : Continuous (twoMassesCurvature H e) := by
    have hh := (hH.continuous_iteratedFDeriv (m := 2) le_rfl)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField N) ℝ ![e, e]).continuous.comp hh
  have hfc : Integrable (twoMassesCurvature H e) μ :=
    (integrable_const (C * ‖e‖ ^ 2)).mono' hfcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        unfold twoMassesCurvature
        refine ((iteratedFDeriv ℝ 2 H z).le_opNorm _).trans ?_
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_two]
        exact mul_le_mul_of_nonneg_right (hC z) (sq_nonneg _))
  have htilt (f : TorusField N → ℝ) :
      Integrable f μ ↔ Integrable (fun z => ρ z * f z) := integrable_tilted_iff hD.1 f
  have hρ' (z : TorusField N) : fderiv ℝ ρ z e = -(ρ z * V z) := by
    have hd := ((hH.differentiable (by norm_num) z).hasFDerivAt.neg.exp).fderiv
    change fderiv ℝ (fun x => Real.exp ((-H) x)) z e = _
    rw [hd]
    simp only [smul_apply, smul_eq_mul, neg_apply, mul_neg]
    rfl
  have ha : Integrable (fun z => fderiv ℝ ρ z e * V z) := by
    simp only [hρ', neg_mul, mul_assoc, ← pow_two]
    exact ((htilt _).1 hVLp.integrable_sq).neg
  have hb : Integrable (fun z => ρ z * fderiv ℝ V z e) := by
    change Integrable (fun z => ρ z * fderiv ℝ (fun y => fderiv ℝ H y e) z e)
    simp only [← twoMasses_curvature_eq_fderiv hH]
    exact (htilt _).1 hfc
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ha hb
    ((htilt _).1 (hVLp.integrable (by norm_num))) (fun z _ => hρ z)
    (fun z _ => hV.differentiable one_ne_zero z)
  have he' : (∫ z, ρ z * twoMassesCurvature H e z) = ∫ z, ρ z * V z ^ 2 := by
    simpa only [twoMasses_curvature_eq_fderiv hH, ← show (fun y => fderiv ℝ H y e) = V from rfl,
      hρ', neg_mul, mul_assoc, ← pow_two, integral_neg, neg_neg] using hi
  simp only [gibbsLaw, integral_tilted, smul_eq_mul, div_eq_mul_inv]
  change (∫ z, ρ z * (∫ y, ρ y)⁻¹ * twoMassesCurvature H e z) =
    ∫ z, ρ z * (∫ y, ρ y)⁻¹ * V z ^ 2
  simp_rw [mul_right_comm _ (∫ y, ρ y)⁻¹, integral_mul_const, he']

end Phi44.Proofs

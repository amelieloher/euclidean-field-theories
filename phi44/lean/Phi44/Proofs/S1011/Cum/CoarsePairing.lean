module

public import Phi44.Proofs.S1011.Cum.WickAverage
import Phi44.Proofs.S1011.Cum.GeneratorIntegral
import Phi44.Proofs.S1011.Cum.ShiftJet
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Wick pairing after averaging a reference link

The coarse Wick pairing in paper lines 3728–3731, obtained by translating
the generating integral before differentiating.
-/

public section

open MeasureTheory
open scoped Matrix ContDiff BigOperators

namespace Phi44.Proofs.Cum

variable {N P : ℕ} [NeZero N] [NeZero P]

private noncomputable def form (M : Matrix (TorusSite N) (TorusSite N) ℝ) :
    TorusField N →L[ℝ] TorusField N →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.proj i)
    ((ContinuousLinearMap.proj i).comp M.mulVecLin.toContinuousLinearMap)

private theorem form_apply (M : Matrix (TorusSite N) (TorusSite N) ℝ) (x y : TorusField N) :
    form M x y = x ⬝ᵥ (M *ᵥ y) := by
  simp only [form, _root_.sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rfl

/-- If a translated coarse expectation is the fine expectation translated
along the link, its Wick pairing differentiates in the transported
covariance directions. -/
theorem integral_coarse_wick_pairing (hquad : GibbsLaw.quadratic.Stmt)
    (b : ℕ) [NeZero b] (n : ℕ) (ν t : ℝ)
    (hC : (refCov b n N ν t).PosDef) (μ : Measure (TorusField P))
    (hμ : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) μ)
    (J : Matrix (TorusSite P) (TorusSite N) ℝ)
    (G : TorusField N → ℝ) (H : TorusField P → ℝ)
    (hG : Measurable G) {K a : ℝ} (hKg : ∀ x, |G x| ≤ K * Real.exp (a * ‖x‖))
    (hH : HasExpGrowthDerivsThrough 4 H)
    (hShift : ∀ f : TorusField N,
      (∫ z, G (z + refCov b n N ν t *ᵥ f) ∂refLaw b n N ν t) =
        ∫ x, H (x + (J * refCov b n N ν t) *ᵥ f) ∂μ)
    (y : Fin 4 → TorusSite N) :
    (∫ x, wickProduct (refCov b n N ν t) 4 y x * G x ∂refLaw b n N ν t) =
      ∫ x, iteratedFDeriv ℝ 4 H x (fun i => (J * refCov b n N ν t) *ᵥ Pi.single (y i) 1) ∂μ := by
  let C := refCov b n N ν t
  let μcoarse := refLaw b n N ν t
  let L : TorusField N →L[ℝ] TorusField P := (J * C).mulVecLin.toContinuousLinearMap
  let l := form (1 : Matrix (TorusSite N) (TorusSite N) ℝ)
  let Q : TorusField N → ℝ := fun f => -(1 / 2 : ℝ) * form C f f
  let e (i : Fin 4) : TorusField N := Pi.single (y i) 1
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.mul ((form C).contDiff.clm_apply contDiff_id)
  have he (f x : TorusField N) : l x f + Q f = f ⬝ᵥ x - 1 / 2 * (f ⬝ᵥ (C *ᵥ f)) := by
    simp only [l, Q, form_apply, Matrix.one_mulVec, dotProduct_comm x, neg_mul, sub_eq_add_neg]
  have htilt : (fun f => ∫ x, Real.exp (l x f + Q f) * G x ∂μcoarse) =
      fun f => ∫ x, H (x + L f) ∂μ := by
    funext f
    simp_rw [he]
    exact (integral_refLaw_exp_linear hquad b n N ν t hC f G).trans (hShift f)
  obtain ⟨hint, hjet⟩ :=
    iteratedFDeriv_integral_generator μcoarse (integrable_exp_norm_refLaw b n N ν t) Q l hQ G hG K a hKg 4 0
  rw [htilt, iteratedFDeriv_integral_translate μ hμ H L 4 hH.1 hH.2 0] at hjet
  have hpoly (x : TorusField N) :
      iteratedFDeriv ℝ 4 (fun f => Real.exp (l x f + Q f)) 0 e =
        wickProduct C 4 y x := by
    simp_rw [he]
    exact generator_derivative_wickProduct C hC.isHermitian.isSymm.eq x y
  obtain ⟨B, d, hB⟩ := hH.2 4 le_rfl
  have hright : Integrable (fun x => (iteratedFDeriv ℝ 4 H (x + L 0)).compContinuousLinearMap
      (fun _ => L)) μ := by
    simp only [map_zero, add_zero]
    refine ((hμ d).const_mul (B * ‖L‖ ^ 4)).mono' ?_ (.of_forall fun x => ?_)
    · exact ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin 4 => L)).continuous.comp
        (hH.1.continuous_iteratedFDeriv le_rfl)).aestronglyMeasurable
    · calc
        _ ≤ ‖iteratedFDeriv ℝ 4 H x‖ * ‖L‖ ^ 4 := by
          simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (iteratedFDeriv ℝ 4 H x).norm_compContinuousLinearMap_le (fun _ => L)
        _ ≤ _ := by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (hB x) (by positivity)
  have heq := congrArg (fun M : (TorusField N) [×4]→L[ℝ] ℝ => M e) hjet
  rw [ContinuousMultilinearMap.integral_apply hright, ContinuousMultilinearMap.integral_apply hint] at heq
  have hL (f : TorusField N) : L f = (J * C) *ᵥ f := rfl
  simpa only [map_zero, add_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.smul_apply, smul_eq_mul, hpoly, mul_comm (G _), hL, Matrix.mulVec_zero] using heq.symm

end Phi44.Proofs.Cum

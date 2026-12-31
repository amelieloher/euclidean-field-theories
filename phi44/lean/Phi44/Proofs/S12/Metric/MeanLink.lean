module

public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Calc.Image
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S7b.Shift.Coercive
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The conditional mean link equation

The mean equation at paper line 3982 follows by applying the conditional
gradient formula to a component of the gradient of the zero-field
conditional potential. Integration by parts gives its conditional mean
as the corresponding entry of the coarse source.
-/

open Filter MeasureTheory Finset
open scoped ContDiff Matrix

namespace Phi44.Proofs

private theorem metric_gibbs_score_zero {X : Type*} [Fintype X] [DecidableEq X]
    {W : (X → ℝ) → ℝ} (hW : ContDiff ℝ 1 W) (hD : HasGibbsDensity W) (u : X)
    (hi : Integrable (sitePartial u W) (gibbsLaw W)) :
    ∫ x, sitePartial u W x ∂gibbsLaw W = 0 := by
  let ρ := fun x => Real.exp (-W x)
  let d : X → ℝ := Pi.single u 1
  have hρ : ContDiff ℝ 1 ρ := hW.neg.exp
  have hρ' (x : X → ℝ) : fderiv ℝ ρ x d = -(ρ x * sitePartial u W x) := by
    have h := ((hW.differentiable (by norm_num) x).hasFDerivAt.neg).exp.fderiv
    change fderiv ℝ ρ x = _ at h
    rw [h]
    simp only [smul_apply, smul_eq_mul, neg_apply, ρ, sitePartial, d, mul_neg, Pi.neg_apply]
  have hi' : Integrable (fun x => ρ x * sitePartial u W x) := by
    simpa only [gibbsLaw, integrable_tilted_iff hD.1, smul_eq_mul, ρ] using hi
  have hiρ : Integrable (fun x => fderiv ℝ ρ x d) := by
    simp_rw [hρ']
    exact hi'.neg
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := d) (f := fun _ => 1) (g := ρ)
    (by
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul]
      exact integrable_zero _ _ _)
    (by simpa only [one_mul] using hiρ) (by simpa only [one_mul] using hD.1)
    (fun x _ => differentiableAt_const (1 : ℝ)) (fun x _ => hρ.differentiable (by norm_num) x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul, integral_zero, neg_zero, hρ',
    integral_neg, neg_eq_zero] at h
  rw [gibbsLaw, integral_tilted]
  change ∫ x, (ρ x / ∫ w, ρ w) • sitePartial u W x = _
  simp only [smul_eq_mul, div_eq_inv_mul, mul_assoc, integral_const_mul, h, mul_zero]

private theorem metric_partial_has_exp_gradient {X : Type*} [Fintype X] [DecidableEq X]
    {W : (X → ℝ) → ℝ} (hW : HasBoundedHigherDerivs W) (u : X) :
    HasExpGradient (sitePartial u W) := by
  let P := ContinuousLinearMap.apply ℝ ℝ (Pi.single u 1 : X → ℝ)
  have hc : ContDiff ℝ 1 (fderiv ℝ W) := hW.contDiff.fderiv_right (by simp)
  have hcont : ContDiff ℝ 1 (sitePartial u W) := P.contDiff.comp hc
  obtain ⟨K, hK⟩ := hW.bounded 2 le_rfl
  refine ⟨hcont.differentiable (by norm_num), K * ‖P‖, 0, fun x => ?_⟩
  have h := P.hasFDerivAt.comp x (hc.differentiable (by norm_num) x).hasFDerivAt
  change HasFDerivAt (sitePartial u W) _ x at h
  rw [h.fderiv, zero_mul, Real.exp_zero, mul_one]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm ‖P‖]
  have hh : ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ W), norm_iteratedFDeriv_fderiv]
    exact hK x
  exact mul_le_mul_of_nonneg_right hh P.opNorm_nonneg

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem metric_coarse_score {V : TorusField (b * N) → ℝ}
    (hV : HasBoundedHigherDerivs V) (s : TorusField N) (u : TorusSite (b * N)) :
    sitePartial u (conditionalPotential b V s) = fun x =>
      sitePartial u (conditionalPotential b V 0) x - ((blockAvg b N)ᵀ *ᵥ s) u := by
  let A : TorusField (b * N) →L[ℝ] ℝ := ∑ y, s y • calcBlockCoordinate b N y
  have he : conditionalPotential b V s = fun x =>
      conditionalPotential b V (0 : TorusField N) x - A x + calcQuadratic s := by
    funext x
    rw [calcConditional_expand]
    simp only [A, _root_.sum_apply, smul_apply, smul_eq_mul]
  have hdiff := (calcPotential_smooth V hV (0 : TorusField N)).differentiable (by norm_num)
  funext x
  rw [he, sitePartial, fderiv_add_const, fderiv_fun_sub (hdiff x) A.differentiableAt,
    A.hasFDerivAt.fderiv, sub_apply]
  congr 1
  simp only [A, _root_.sum_apply, smul_apply, smul_eq_mul, calcBlockCoordinate_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- The expected Hessian-link product is the deterministic adjoint block
map, entry by entry. This proves the conditional equation used at paper
line 3982 with an integrability witness. -/
public theorem metric_conditional_mean_link (hGrad : ConditionalExpectation.Gradient.Stmt)
    {V : TorusField (b * N) → ℝ} (hV : HasBoundedHigherDerivs V) {c : ℝ} (hc : 0 < c)
    (hH : ∀ s : TorusField N, HessianGE c (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : ∀ s, IsTransfer b V s (J s))
    (s : TorusField N) (u : TorusSite (b * N)) (y : TorusSite N) :
    let G := fun x => ((hessian V x + (blockAvg b N)ᵀ * blockAvg b N) * J s x) u y
    Integrable G (conditionalLaw b V s) ∧
      ∫ x, G x ∂conditionalLaw b V s = (blockAvg b N) y u := by
  let W₀ := conditionalPotential b V (0 : TorusField N)
  let D := fun (t : TorusField N) => ((blockAvg b N)ᵀ *ᵥ t) u
  obtain ⟨hD, hi, _, hg⟩ := hGrad b N V c hc hV hH J hJ (sitePartial u W₀)
    (metric_partial_has_exp_gradient (shift_conditional_bounded hV 0) u)
  have hmean (t : TorusField N) :
      ∫ x, sitePartial u W₀ x ∂conditionalLaw b V t = D t := by
    have hpt : sitePartial u (conditionalPotential b V t) = fun x => sitePartial u W₀ x - D t :=
      metric_coarse_score hV t u
    have : IsProbabilityMeasure (conditionalLaw b V t) := (hD t).isProbabilityMeasure
    have hi' : Integrable (sitePartial u (conditionalPotential b V t)) (conditionalLaw b V t) := by
      rw [hpt]
      exact (hi t).sub (integrable_const _)
    have hz := metric_gibbs_score_zero ((calcPotential_smooth V hV t).of_le (by norm_num)) (hD t) u hi'
    change ∫ x, sitePartial u (conditionalPotential b V t) x ∂conditionalLaw b V t = 0 at hz
    rw [hpt, integral_sub (hi t) (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_eq_zero] at hz
    exact hz
  have hDder : sitePartial y D s = (blockAvg b N) y u := by
    let A : TorusField N →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj u).comp ((blockAvg b N)ᵀ).mulVecLin.toContinuousLinearMap
    change sitePartial y (fun t => A t) s = _
    rw [sitePartial, show fderiv ℝ (fun t => A t) s = A from A.hasFDerivAt.fderiv]
    change (((blockAvg b N)ᵀ) *ᵥ Pi.single y 1) u = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hV₂ : ContDiff ℝ 2 V := hV.contDiff.of_le (by simp)
  have he (x : TorusField (b * N)) (v : TorusSite (b * N)) :
      sitePartial v (sitePartial u V) x = hessian V x u v := by
    rw [← (mix_hessian_isSymm hV.contDiff x).apply u v]
    rw [gibbs_secondPartial hV₂, hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
    rfl
  have hgram (v : TorusSite (b * N)) :
      ((blockAvg b N)ᵀ * blockAvg b N) v u = ((blockAvg b N)ᵀ * blockAvg b N) u v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have heq : (fun x => ∑ v, J s x v y * sitePartial v (sitePartial u W₀) x) =
      fun x => ((hessian V x + (blockAvg b N)ᵀ * blockAvg b N) * J s x) u y := by
    funext x
    simp only [W₀, shift_conditional_secondPartial hV₂, he, hgram, Matrix.mul_apply, Matrix.add_apply]
    exact sum_congr rfl fun v _ => mul_comm _ _
  have h := hg s y
  rw [heq, funext hmean, hDder] at h
  exact ⟨h.1, h.2.symm⟩

end Phi44.Proofs

module

public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S12.WeakCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Brascamp–Lieb bounds with the scalar lower bounds on the Hessian
used in (e.fluct) and at the terminal level of Lemma 8.20. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44.Proofs.Odd

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Brascamp–Lieb with the inverse Hessian estimated by the reciprocal
of a positive lower bound on the Hessian. -/
private theorem variance_le_gradient (hBL : BrascampLieb.Stmt)
    {H F : (V → ℝ) → ℝ} {c : ℝ} (hc : 0 < c) (hH : ContDiff ℝ 2 H)
    (hHess : HessianGE c H) (hF : HasExpGradient F)
    (hgrad : Integrable (fun φ => ∑ x, sitePartial x F φ ^ 2) (gibbsLaw H)) :
    MemLp F 2 (gibbsLaw H) ∧ variance F (gibbsLaw H) ≤ ∫ φ, (∑ x, sitePartial x F φ ^ 2) / c ∂gibbsLaw H := by
  let A (φ : V → ℝ) : Matrix V V ℝ := fun x y => sitePartial x (sitePartial y H) φ
  have hform (φ v : V → ℝ) : c * (∑ x, v x ^ 2) ≤ v ⬝ᵥ (A φ *ᵥ v) := by
    simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, A] using hHess φ v
  have hinv (φ : V → ℝ) : IsUnit (A φ) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w h
    have hz : A φ *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hn := hform φ (v - w)
    rw [hz, dotProduct_zero] at hn
    funext x
    have hs := Finset.single_le_sum (f := fun i : V => (v - w) i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ x)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (hs.trans (nonpos_of_mul_nonpos_right hn hc)) (sq_nonneg _)))
  let grad (φ : V → ℝ) (x : V) := sitePartial x F φ
  let z (φ : V → ℝ) := (A φ)⁻¹ *ᵥ grad φ
  have hsol (φ : V → ℝ) : A φ *ᵥ z φ = grad φ := by
    simp only [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hinv φ)), Matrix.one_mulVec]
  obtain ⟨_, hBLF⟩ := hBL V H c hc hH hHess
  obtain ⟨hLp, hInt, hVar⟩ := hBLF F hF z (fun φ x => congrFun (hsol φ) x)
  refine ⟨hLp, hVar.trans ?_⟩
  have hpair (φ : V → ℝ) : ∑ x, grad φ x * z φ x ≤ (∑ x, grad φ x ^ 2) / c := by
    have hz := hform φ (z φ)
    rw [hsol] at hz
    have hz' : c * (∑ x, z φ x ^ 2) ≤ ∑ x, grad φ x * z φ x := by
      simpa only [dotProduct, mul_comm (z φ _) (grad φ _)] using hz
    have hsq : ∑ x, (c * z φ x - grad φ x) ^ 2 ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : ∑ x, (c * z φ x - grad φ x) ^ 2 =
        c ^ 2 * (∑ x, z φ x ^ 2) - 2 * c * (∑ x, grad φ x * z φ x) + ∑ x, grad φ x ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hid] at hsq
    apply (le_div_iff₀ hc).mpr
    have hscaled := mul_le_mul_of_nonneg_left hz' hc.le
    nlinarith only [hscaled, hsq]
  exact integral_mono hInt (hgrad.div_const c) hpair

private theorem component_partial {F : (V → ℝ) → ℂ} (hF : Differentiable ℝ F)
    (L : ℂ →L[ℝ] ℝ) (x : V) (φ : V → ℝ) :
    sitePartial x (L ∘ F) φ = L (partialAt F x φ) := by
  unfold sitePartial partialAt
  rw [(L.hasFDerivAt.comp φ (hF φ).hasFDerivAt).fderiv]
  rfl

/-- Apply the real Brascamp–Lieb inequality to both components. The
centering and the gradient integral are both taken under the Gibbs law. -/
public theorem centered_sq_le_gradient (hBL : BrascampLieb.Stmt)
    {H : (V → ℝ) → ℝ} {F : (V → ℝ) → ℂ} {c : ℝ} (hc : 0 < c)
    (hH : ContDiff ℝ 2 H) (hHess : HessianGE c H)
    (hF : Differentiable ℝ F)
    (hRe : HasExpGradient (Complex.reCLM ∘ F)) (hIm : HasExpGradient (Complex.imCLM ∘ F))
    (hGrad : ∀ x, MemLp (partialAt F x) 2 (gibbsLaw H)) :
    MemLp F 2 (gibbsLaw H) ∧
      sqNorm (gibbsLaw H) (fun φ => F φ - ∫ ψ, F ψ ∂gibbsLaw H) ≤
        ENNReal.ofReal c⁻¹ * sqNormField (gibbsLaw H) (classicalGrad F) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := (hBL V H c hc hH hHess).1.isProbabilityMeasure
  let R := Complex.reCLM ∘ F
  let I := Complex.imCLM ∘ F
  have hr (x : V) : MemLp (sitePartial x R) 2 μ := by
    rw [show sitePartial x R = Complex.reCLM ∘ partialAt F x from
      funext (component_partial hF Complex.reCLM x)]
    exact Complex.reCLM.comp_memLp' (hGrad x)
  have hi (x : V) : MemLp (sitePartial x I) 2 μ := by
    rw [show sitePartial x I = Complex.imCLM ∘ partialAt F x from
      funext (component_partial hF Complex.imCLM x)]
    exact Complex.imCLM.comp_memLp' (hGrad x)
  have hInt {f : (V → ℝ) → ℝ} (hf : MemLp f 2 μ) : Integrable (fun φ => f φ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (p := 2) (by decide)
  have hrg : Integrable (fun φ => ∑ x, sitePartial x R φ ^ 2) μ :=
    integrable_finsetSum _ fun x _ => hInt (hr x)
  have hig : Integrable (fun φ => ∑ x, sitePartial x I φ ^ 2) μ :=
    integrable_finsetSum _ fun x _ => hInt (hi x)
  obtain ⟨hR, hRv⟩ := variance_le_gradient (F := R) hBL hc hH hHess hRe hrg
  obtain ⟨hI, hIv⟩ := variance_le_gradient (F := I) hBL hc hH hHess hIm hig
  have hR' : MemLp (fun φ => (R φ : ℂ)) 2 μ := hR.ofReal
  have hI' : MemLp (fun φ => (I φ : ℂ)) 2 μ := hI.ofReal
  have hI'' : MemLp (fun φ => (I φ : ℂ) * Complex.I) 2 μ := hI'.mul_const _
  have hsum : MemLp ((fun φ => (R φ : ℂ)) + (fun φ => (I φ : ℂ) * Complex.I)) 2 μ :=
    hR'.add hI''
  have hLp : MemLp F 2 μ :=
    hsum.ae_eq (ae_of_all _ fun φ => Complex.re_add_im (F φ))
  have hFi := hLp.integrable (by norm_num)
  have hmeanR : (∫ φ, R φ ∂μ) = (∫ φ, F φ ∂μ).re :=
    Complex.reCLM.integral_comp_comm hFi
  have hmeanI : (∫ φ, I φ ∂μ) = (∫ φ, F φ ∂μ).im :=
    Complex.imCLM.integral_comp_comm hFi
  have hcenter (φ : V → ℝ) :
      ‖F φ - ∫ ψ, F ψ ∂μ‖ ^ 2 =
        (R φ - ∫ ψ, R ψ ∂μ) ^ 2 + (I φ - ∫ ψ, I ψ ∂μ) ^ 2 := by
    rw [hmeanR, hmeanI, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [R, I, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.sub_re, Complex.sub_im, pow_two]
  have hentry (φ : V → ℝ) (x : V) : ‖partialAt F x φ‖ ^ 2 =
      sitePartial x R φ ^ 2 + sitePartial x I φ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [R, I, component_partial hF, Complex.normSq_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, pow_two]
  have hcentInt : Integrable (fun φ => ‖F φ - ∫ ψ, F ψ ∂μ‖ ^ 2) μ :=
    (hLp.sub (memLp_const (∫ ψ, F ψ ∂μ))).integrable_norm_pow (p := 2) (by decide)
  have hgradInt : Integrable (fun φ => ∑ x, ‖partialAt F x φ‖ ^ 2) μ :=
    integrable_finsetSum _ fun x _ => (hGrad x).integrable_norm_pow (p := 2) (by decide)
  refine ⟨hLp, ?_⟩
  change (∫⁻ φ, ‖F φ - ∫ ψ, F ψ ∂μ‖ₑ ^ 2 ∂μ) ≤
    ENNReal.ofReal c⁻¹ * ∫⁻ φ, ∑ x, ‖partialAt F x φ‖ₑ ^ 2 ∂μ
  have hl (φ : V → ℝ) :
      (∑ x, ‖partialAt F x φ‖ₑ ^ 2) = ENNReal.ofReal (∑ x, ‖partialAt F x φ‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hl, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hcentInt (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgradInt
      (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [hcenter, hentry, Finset.sum_add_distrib]
  have hRc : Integrable (fun φ => (R φ - ∫ ψ, R ψ ∂μ) ^ 2) μ :=
    hInt (hR.sub (memLp_const _))
  have hIc : Integrable (fun φ => (I φ - ∫ ψ, I ψ ∂μ) ^ 2) μ :=
    hInt (hI.sub (memLp_const _))
  rw [integral_add hRc hIc,
    integral_add hrg hig, mul_add]
  rw [variance_eq_integral hRe.differentiable.continuous.measurable.aemeasurable, integral_div,
    div_eq_mul_inv, mul_comm _ c⁻¹] at hRv
  rw [variance_eq_integral hIm.differentiable.continuous.measurable.aemeasurable, integral_div,
    div_eq_mul_inv, mul_comm _ c⁻¹] at hIv
  exact add_le_add hRv hIv

end Phi44.Proofs.Odd

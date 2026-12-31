module

public import KPZ.Proofs.Sec05.Gauss.Relative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
Integration of the divergence inequality in Step 2 of Lemma 5.5.
-/

open Filter MeasureTheory
open scoped RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem gauss_partial_integral_zero {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (v : E) :
    (∫ x, fderiv ℝ φ x v) = 0 := by
  have hd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (fun x => fderiv ℝ φ x v) := hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E)) (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable one_ne_zero x)
  simpa only [one_mul, fderiv_const_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] using he

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_divergence_eq_sum (B : E → E) (x : E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    gaussDivergence B x = ∑ i, inner ℝ (b i) (fderiv ℝ B x (b i)) := by
  unfold gaussDivergence
  exact LinearMap.trace_eq_sum_inner _ b

/-- A compactly supported continuously differentiable vector field has zero integral
of its divergence. -/
public theorem gauss_integral_divergence_zero {B : E → E} (hB : ContDiff ℝ 1 B)
    (hc : HasCompactSupport B) : (∫ x, gaussDivergence B x) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let p (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := innerSL ℝ (b i)
  have hd (i : Fin (Module.finrank ℝ E)) (x : E) :
      fderiv ℝ (fun y => p i (B y)) x (b i) =
        inner ℝ (b i) (fderiv ℝ B x (b i)) := by
    have H := (p i).hasFDerivAt.comp x ((hB.differentiable one_ne_zero x).hasFDerivAt)
    have h := H.fderiv
    change fderiv ℝ (fun y => p i (B y)) x = (p i).comp (fderiv ℝ B x) at h
    rw [h]
    rfl
  have hc' (i : Fin (Module.finrank ℝ E)) : HasCompactSupport (fun y => p i (B y)) :=
    hc.comp_left (map_zero (p i))
  have hB' (i : Fin (Module.finrank ℝ E)) : ContDiff ℝ 1 (fun y => p i (B y)) :=
    (p i).contDiff.comp hB
  have hI (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => fderiv ℝ (fun y => p i (B y)) x (b i)) :=
    (((hB' i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc' i).fderiv_apply ℝ (b i))
  simp_rw [gauss_divergence_eq_sum B _ b, ← hd]
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp only [gauss_partial_integral_zero (hB' _) (hc' _), Finset.sum_const_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Product rule for the divergence of a scalar times a vector field. -/
public theorem gauss_divergence_smul {B : E → E} {F : E → ℝ} {x : E}
    (hB : DifferentiableAt ℝ B x) (hF : DifferentiableAt ℝ F x) :
    gaussDivergence (fun y => F y • B y) x =
      F x * gaussDivergence B x + fderiv ℝ F x (B x) := by
  have hd : fderiv ℝ (fun y => F y • B y) x =
      F x • fderiv ℝ B x + (fderiv ℝ F x).smulRight (B x) :=
    (hF.hasFDerivAt.smul hB.hasFDerivAt).fderiv
  unfold gaussDivergence
  rw [hd]
  change LinearMap.trace ℝ E
    (F x • (fderiv ℝ B x).toLinearMap + ((fderiv ℝ F x).toLinearMap).smulRight (B x)) = _
  rw [map_add, map_smul, LinearMap.trace_smulRight]
  rfl

private theorem gauss_divergence_integrable {B : E → E} (hB : ContDiff ℝ 1 B)
    (hc : HasCompactSupport B) : Integrable (gaussDivergence B) := by
  let b := stdOrthonormalBasis ℝ E
  have hc' (i : Fin (Module.finrank ℝ E)) :
      HasCompactSupport (fun x => inner ℝ (b i) (fderiv ℝ B x (b i))) :=
    (hc.fderiv_apply ℝ (b i)).comp_left (map_zero (innerSL ℝ (b i)))
  have hi (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun x => inner ℝ (b i) (fderiv ℝ B x (b i))) :=
    ((innerSL ℝ (b i)).continuous.comp
      ((hB.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hc' i)
  change Integrable (fun x => gaussDivergence B x)
  simp_rw [gauss_divergence_eq_sum B _ b]
  exact integrable_finsetSum _ (fun i _ => hi i)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_contact_absorption_point {B : E → E} {W M g : E → ℝ}
    {x : E} {K A : ℝ} (hK : 1 ≤ K) (hMx : 0 ≤ M x)
    (hB : DifferentiableAt ℝ B x) (hM : DifferentiableAt ℝ M x)
    (hg : DifferentiableAt ℝ g x) (hdiv : W x / 2 - A ≤ gaussDivergence B x)
    (hBsq : ‖B x‖ ^ 2 ≤ K * W x)
    (hBM : ‖B x‖ * ‖fderiv ℝ M x‖ ≤ (1 / 16 : ℝ) * W x * M x) :
    (1 / 4 : ℝ) * (W x * (M x ^ 2 * g x ^ 2)) ≤
      gaussDivergence (fun y => (M y ^ 2 * g y ^ 2) • B y) x +
        (A * (M x ^ 2 * g x ^ 2) + (8 * K) * (M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2)) := by
  let F : E → ℝ := fun y => M y ^ 2 * g y ^ 2
  have hF : DifferentiableAt ℝ F x := (hM.pow 2).mul (hg.pow 2)
  have he : fderiv ℝ F x (B x) =
      2 * M x * g x ^ 2 * fderiv ℝ M x (B x) +
        2 * M x ^ 2 * g x * fderiv ℝ g x (B x) := by
    have H := ((hM.hasFDerivAt.pow 2).mul (hg.hasFDerivAt.pow 2)).fderiv
    change fderiv ℝ F x = _ at H
    rw [H]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Nat.reduceSub, pow_one]
    ring
  have htermM : -(2 * M x * g x ^ 2 * fderiv ℝ M x (B x)) ≤
      (1 / 8 : ℝ) * (W x * F x) := by
    have hm := (neg_le_abs (fderiv ℝ M x (B x))).trans
      ((Real.norm_eq_abs _).ge.trans ((fderiv ℝ M x).le_opNorm (B x)))
    rw [mul_comm] at hm
    have h := mul_le_mul_of_nonneg_left (hm.trans hBM)
      (by positivity : 0 ≤ 2 * M x * g x ^ 2)
    dsimp only [F]
    linarith only [h]
  have htermG : -(2 * M x ^ 2 * g x * fderiv ℝ g x (B x)) ≤
      (1 / 8 : ℝ) * (W x * F x) + (8 * K) * (M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2) := by
    have hK₀ : 0 < K := zero_lt_one.trans_le hK
    have hle : -(g x * fderiv ℝ g x (B x)) ≤ |g x| * (‖fderiv ℝ g x‖ * ‖B x‖) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _).ge.trans ((fderiv ℝ g x).le_opNorm (B x))) (abs_nonneg _)
    have hsq := sq_nonneg (|g x| * ‖B x‖ - 8 * K * ‖fderiv ℝ g x‖)
    have hB' := mul_le_mul_of_nonneg_left hBsq (sq_nonneg (g x))
    have hY : 2 * (|g x| * (‖fderiv ℝ g x‖ * ‖B x‖)) ≤
        (1 / 8 : ℝ) * (W x * g x ^ 2) + (8 * K) * ‖fderiv ℝ g x‖ ^ 2 := by
      apply le_of_mul_le_mul_left ?_ hK₀
      nlinarith only [hsq, hB', sq_abs (g x)]
    have h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hle (by norm_num : 0 ≤ (2 : ℝ))).trans hY) (sq_nonneg (M x))
    dsimp only [F]
    linarith only [h]
  have H := (mul_le_mul_of_nonneg_left hdiv (by dsimp only [F]; positivity : 0 ≤ F x))
  rw [gauss_divergence_smul hB hF, he]
  dsimp only [F] at H htermM htermG ⊢
  linarith only [H, htermM, htermG]

/-- Integrated absorption in Step 2. The hypotheses constrain only the smooth vector
field and its pointwise interaction with the weight. -/
public theorem gauss_contact_absorption {B : E → E} {W M g : E → ℝ} {K A : ℝ}
    (hK : 1 ≤ K) (hB : ContDiff ℝ 1 B) (hW : Continuous W)
    (hM : ContDiff ℝ 1 M) (hM₀ : ∀ x, 0 ≤ M x) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g)
    (hdiv : ∀ x, W x / 2 - A ≤ gaussDivergence B x)
    (hBsq : ∀ x, ‖B x‖ ^ 2 ≤ K * W x)
    (hBM : ∀ x, ‖B x‖ * ‖fderiv ℝ M x‖ ≤ (1 / 16 : ℝ) * W x * M x) :
    (∫ x, W x * (M x ^ 2 * g x ^ 2)) ≤
      (4 * A) * (∫ x, M x ^ 2 * g x ^ 2) + (32 * K) * (∫ x, M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2) := by
  let F : E → ℝ := fun x => M x ^ 2 * g x ^ 2
  let V : E → E := fun x => F x • B x
  let D : E → ℝ := fun x => M x ^ 2 * ‖fderiv ℝ g x‖ ^ 2
  have hF : ContDiff ℝ 1 F := (hM.pow 2).mul (hg.pow 2)
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact hgc ?_
    intro x hx
    by_contra hn
    exact hx (by simp only [F, image_eq_zero_of_notMem_tsupport hn,
      zero_pow (by decide : 2 ≠ 0), mul_zero])
  have hV : ContDiff ℝ 1 V := hF.smul hB
  have hVc : HasCompactSupport V := hFc.smul_right
  have hI₀ : Integrable F := hF.continuous.integrable_of_hasCompactSupport hFc
  have hI₁ : Integrable (fun x => W x * F x) :=
    (hW.mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left
  have hI₂ : Integrable D := by
    have hc : HasCompactSupport D := by
      refine HasCompactSupport.of_support_subset_isCompact (hgc.fderiv ℝ) ?_
      intro x hx
      by_contra hn
      exact hx (by simp only [D, image_eq_zero_of_notMem_tsupport hn,
        norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero])
    exact ((hM.continuous.pow 2).mul ((hg.continuous_fderiv one_ne_zero).norm.pow 2))
      |>.integrable_of_hasCompactSupport hc
  have hI₃ := gauss_divergence_integrable hV hVc
  have h := integral_mono (hI₁.const_mul (1 / 4)) (hI₃.add ((hI₀.const_mul A).add
      (hI₂.const_mul (8 * K)))) fun x =>
    gauss_contact_absorption_point hK (hM₀ x) (hB.differentiable one_ne_zero x)
      (hM.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
      (hdiv x) (hBsq x) (hBM x)
  have hiR : Integrable (fun x => A * F x + (8 * K) * D x) :=
    (hI₀.const_mul A).add (hI₂.const_mul (8 * K))
  change (∫ x, (1 / 4 : ℝ) * (W x * F x)) ≤
    ∫ x, gaussDivergence V x + (A * F x + (8 * K) * D x) at h
  rw [integral_const_mul, integral_add hI₃ hiR, gauss_integral_divergence_zero hV hVc,
    zero_add, integral_add (hI₀.const_mul A) (hI₂.const_mul (8 * K)),
    integral_const_mul, integral_const_mul] at h
  change (∫ x, W x * F x) ≤ (4 * A) * (∫ x, F x) + (32 * K) * (∫ x, D x)
  linarith only [h]

end KPZ

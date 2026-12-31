module

public import SigmaModel.Statements.Bg.Sphere.IntegrationByParts
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# RotationIBP and RotationIBPComplex

The one-site adjoint fixes the exterior spins as at L3862 and L4307–L4325
and uses area invariance as at L5731–L5734. The complex identity uses the
antilinear first slot at L216–L222 and the integration by parts at L7400.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_ambientConfig : Continuous (ambientConfig (ι := ι) (n := n)) :=
  continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)

private theorem continuous_rotDeriv (x : ι) (A : Amb n →L[ℝ] Amb n)
    {F : (ι → Amb n) → E} (hF : ContDiff ℝ 1 F) :
    Continuous (rotDeriv x A F) :=
  (hF.continuous_fderiv (by simp)).clm_apply (siteGenerator x A).continuous

omit [DecidableEq ι] in
private theorem integrable_smul_config {w : Config ι n → ℝ} {f : Config ι n → E}
    (hw : Integrable w (productUnif ι n)) (hf : Continuous f) :
    Integrable (fun q => w q • f q) (productUnif ι n) := by
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hw.smul_bdd C hf.aestronglyMeasurable (Filter.Eventually.of_forall fun q => hC q trivial)

omit [Fintype ι] in
private noncomputable def siteFlow (x : ι) (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n)
    (t : ℝ) : Config ι n → Config ι n :=
  siteRot fun y => if y = x then g t else LinearIsometryEquiv.refl ℝ (Amb n)

omit [Fintype ι] in
private theorem siteFlow_of_ne (x : ι) (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n)
    (t : ℝ) (q : Config ι n) {y : ι} (hy : y ≠ x) : siteFlow x g t q y = q y := by
  apply Subtype.ext
  simp [siteFlow, siteRot, rotSpin, hy]

omit [Fintype ι] in
private theorem siteFlow_zero (x : ι) (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg0 : ∀ v, g 0 v = v) (q : Config ι n) : siteFlow x g 0 q = q := by
  funext y
  by_cases hy : y = x
  · subst y
    apply Subtype.ext
    simpa only [siteFlow, siteRot, rotSpin, ite_true] using hg0 (q x)
  · exact siteFlow_of_ne x g 0 q hy

private theorem hasDerivAt_ambient_siteFlow (x : ι) (A : Amb n →L[ℝ] Amb n)
    (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : ∀ t v, HasDerivAt (fun s => g s v) (A (g t v)) t)
    (q : Config ι n) (t : ℝ) :
    HasDerivAt (fun s => ambientConfig (siteFlow x g s q))
      (siteGenerator x A (ambientConfig (siteFlow x g t q))) t := by
  apply hasDerivAt_pi.mpr
  intro y
  by_cases hy : y = x
  · subst y
    simpa [ambientConfig, siteFlow, siteRot, rotSpin, siteGenerator] using hg t (q x)
  · simpa [ambientConfig, siteFlow_of_ne x g _ q hy, siteGenerator, Pi.single_eq_of_ne hy] using
      hasDerivAt_const t (q y : Amb n)

private theorem measurePreserving_siteFlow (x : ι) (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n)
    (t : ℝ) : MeasurePreserving (siteFlow x g t) (productUnif ι n) (productUnif ι n) :=
  ProductRotation.proof n _

private theorem integral_comp_siteFlow (x : ι) (g : ℝ → Amb n ≃ₗᵢ[ℝ] Amb n) (t : ℝ)
    {H : Config ι n → E} (hH : AEStronglyMeasurable H (productUnif ι n)) :
    (∫ q, H (siteFlow x g t q) ∂productUnif ι n) = ∫ q, H q ∂productUnif ι n := by
  have hp := measurePreserving_siteFlow x g t
  have hm : AEStronglyMeasurable H ((productUnif ι n).map (siteFlow x g t)) :=
    hp.map_eq.symm ▸ hH
  simpa only [hp.map_eq] using (integral_map hp.measurable.aemeasurable hm).symm

private theorem integral_weighted_rotDeriv [CompleteSpace E]
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    {F : (ι → Amb n) → E} (hF : ContDiff ℝ 1 F) {w : Config ι n → ℝ}
    (hw : Integrable w (productUnif ι n))
    (hwext : ∀ q r, (∀ y, y ≠ x → q y = r y) → w q = w r) :
    (∫ q, w q • rotDeriv x A F (ambientConfig q) ∂productUnif ι n) = 0 := by
  obtain ⟨g, _, hg0, _, hgd⟩ := RotationFlow.proof n A hA
  let H (q : Config ι n) := w q • F (ambientConfig q)
  let f (t : ℝ) (q : Config ι n) := H (siteFlow x g t q)
  let D (q : Config ι n) := rotDeriv x A F (ambientConfig q)
  let f' (t : ℝ) (q : Config ι n) := w q • D (siteFlow x g t q)
  have hH : Integrable H (productUnif ι n) :=
    integrable_smul_config hw (hF.continuous.comp continuous_ambientConfig)
  have hD : Continuous D := (continuous_rotDeriv x A hF).comp continuous_ambientConfig
  have hf (t : ℝ) : Integrable (f t) (productUnif ι n) :=
    (measurePreserving_siteFlow x g t).integrable_comp_of_integrable hH
  have hf'0 : f' 0 = fun q => w q • D q := by
    funext q
    simp only [f', siteFlow_zero x g hg0]
  have hfd (q : Config ι n) (t : ℝ) : HasDerivAt (fun s => f s q) (f' t q) t := by
    have hwflow (s : ℝ) : w (siteFlow x g s q) = w q :=
      hwext _ _ (fun y hy => siteFlow_of_ne x g s q hy)
    have hd := ((hF.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_ambient_siteFlow x A g hgd q t)
    have heq : (fun s => f s q) = w q • (F ∘ fun s => ambientConfig (siteFlow x g s q)) := by
      funext s
      change w (siteFlow x g s q) • F (ambientConfig (siteFlow x g s q)) = _
      rw [hwflow]
      rfl
    rw [heq]
    exact hd.const_smul (w q)
  have : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have hbound (q : Config ι n) (t : ℝ) : ‖f' t q‖ ≤ C * ‖w q‖ := by
    rw [show f' t q = w q • D (siteFlow x g t q) from rfl, norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ trivial) (norm_nonneg _)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := f') (s := Set.univ) (bound := fun q => C * ‖w q‖)
    Filter.univ_mem (Filter.Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (hf 0)
    (hf'0.symm ▸ (integrable_smul_config hw hD).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q t _ => hbound q t) (hw.norm.const_mul C)
    (Filter.Eventually.of_forall fun q t _ => hfd q t)).2
  have he : (fun t => ∫ q, f t q ∂productUnif ι n) =
      fun _ : ℝ => ∫ q, H q ∂productUnif ι n :=
    funext fun t => integral_comp_siteFlow x g t hH.aestronglyMeasurable
  rw [he, hf'0] at hdiff
  exact hdiff.unique (hasDerivAt_const _ _)

private theorem weighted_adjoint_of_sub [CompleteSpace E]
    (x : ι) (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A)
    {G L R : (ι → Amb n) → E} (hG : ContDiff ℝ 1 G)
    (hL : Continuous L) (hR : Continuous R)
    (hderiv : ∀ p, rotDeriv x A G p = L p - R p)
    {w : Config ι n → ℝ} (hw : Integrable w (productUnif ι n))
    (hwext : ∀ q r, (∀ y, y ≠ x → q y = r y) → w q = w r) :
    let l := fun q : Config ι n => w q • L (ambientConfig q)
    let r := fun q : Config ι n => w q • R (ambientConfig q)
    Integrable l (productUnif ι n) ∧ Integrable r (productUnif ι n) ∧
      (∫ q, l q ∂productUnif ι n) = ∫ q, r q ∂productUnif ι n := by
  dsimp only
  have hl := integrable_smul_config hw (hL.comp continuous_ambientConfig)
  have hr := integrable_smul_config hw (hR.comp continuous_ambientConfig)
  simp only [Function.comp_apply] at hl hr
  have hzero := integral_weighted_rotDeriv x A hA hG hw hwext
  simp only [hderiv, smul_sub] at hzero
  rw [integral_sub hl hr, sub_eq_zero] at hzero
  exact ⟨hl, hr, hzero⟩

private theorem rotDeriv_exp_smul (x : ι) (A : Amb n →L[ℝ] Amb n)
    {U : (ι → Amb n) → ℝ} {H : (ι → Amb n) → E}
    (hU : Differentiable ℝ U) (hH : Differentiable ℝ H) (p : ι → Amb n) :
    rotDeriv x A (fun v => Real.exp (-U v) • H v) p =
      Real.exp (-U p) • (rotDeriv x A H p - rotDeriv x A U p • H p) := by
  have h := (hU p).hasFDerivAt.neg.exp.smul (hH p).hasFDerivAt
  simp only [Pi.neg_apply] at h
  unfold rotDeriv
  change fderiv ℝ ((fun v => Real.exp (-U v)) • H) p (siteGenerator x A p) = _
  rw [h.fderiv]
  simp [smul_smul, sub_eq_add_neg]

private theorem rotDeriv_smul (x : ι) (A : Amb n →L[ℝ] Amb n)
    {c : (ι → Amb n) → ℝ} {F : (ι → Amb n) → E}
    (hc : Differentiable ℝ c) (hF : Differentiable ℝ F) (p : ι → Amb n) :
    rotDeriv x A (fun v => c v • F v) p = c p • rotDeriv x A F p + rotDeriv x A c p • F p := by
  have h := (hc p).hasFDerivAt.smul (hF p).hasFDerivAt
  unfold rotDeriv
  change fderiv ℝ (c • F) p (siteGenerator x A p) = _
  rw [h.fderiv]
  simp

theorem RotationIBP.proof : RotationIBP.Stmt := by
  intro ι E _ _ _ _ _ n x A F U c w hA hF hU hc hw hwext
  have hExp : ContDiff ℝ 1 (fun p => Real.exp (-U p)) := hU.neg.exp
  have hTest : ContDiff ℝ 1 (fun p => c p • F p) := hc.smul hF
  let L (p : ι → Amb n) := (Real.exp (-U p) * c p) • rotDeriv x A F p
  let R (p : ι → Amb n) :=
    (Real.exp (-U p) * (c p * rotDeriv x A U p - rotDeriv x A c p)) • F p
  have hL : Continuous L :=
    (hExp.continuous.mul hc.continuous).smul (continuous_rotDeriv x A hF)
  have hR : Continuous R :=
    (hExp.continuous.mul ((hc.continuous.mul (continuous_rotDeriv x A hU)).sub
      (continuous_rotDeriv x A hc))).smul hF.continuous
  have hderiv (p : ι → Amb n) :
      rotDeriv x A (fun v => Real.exp (-U v) • (c v • F v)) p = L p - R p := by
    rw [rotDeriv_exp_smul x A (hU.differentiable (by simp)) (hTest.differentiable (by simp)),
      rotDeriv_smul x A (hc.differentiable (by simp)) (hF.differentiable (by simp)),
      add_sub_assoc, smul_smul, ← sub_smul, mul_comm (rotDeriv x A U p) (c p),
      ← neg_sub (c p * rotDeriv x A U p) (rotDeriv x A c p),
      neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul, smul_smul]
  simpa only [L, R, smul_smul, mul_assoc] using
    weighted_adjoint_of_sub x A hA (hExp.smul hTest) hL hR hderiv hw hwext

private theorem rotDeriv_star_mul (x : ι) (A : Amb n →L[ℝ] Amb n)
    {F c : (ι → Amb n) → ℂ} (hF : Differentiable ℝ F) (hc : Differentiable ℝ c)
    (p : ι → Amb n) :
    rotDeriv x A (fun v => star (F v) * c v) p =
      star (rotDeriv x A F p) * c p + star (F p) * rotDeriv x A c p := by
  have h := (hF p).hasFDerivAt.star.mul (hc p).hasFDerivAt
  unfold rotDeriv
  change fderiv ℝ ((fun v => star (F v)) * c) p (siteGenerator x A p) = _
  rw [h.fderiv]
  simp [smul_eq_mul, mul_comm (c p), add_comm]

theorem RotationIBPComplex.proof : RotationIBPComplex.Stmt := by
  intro ι _ _ n x A F c U w hA hF hU hc hw hwext
  have hExp : ContDiff ℝ 1 (fun p => Real.exp (-U p)) := hU.neg.exp
  have hStar : ContDiff ℝ 1 (fun p => star (F p)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.contDiff.comp hF
  have hTest : ContDiff ℝ 1 (fun p => star (F p) * c p) := hStar.mul hc
  let L (p : ι → Amb n) := Real.exp (-U p) • (star (rotDeriv x A F p) * c p)
  let R (p : ι → Amb n) :=
    Real.exp (-U p) • (star (F p) * (rotDeriv x A U p • c p - rotDeriv x A c p))
  have hL : Continuous L :=
    hExp.continuous.smul ((continuous_rotDeriv x A hF).star.mul hc.continuous)
  have hR : Continuous R :=
    hExp.continuous.smul (hStar.continuous.mul
      (((continuous_rotDeriv x A hU).smul hc.continuous).sub (continuous_rotDeriv x A hc)))
  have hderiv (p : ι → Amb n) :
      rotDeriv x A (fun v => Real.exp (-U v) • (star (F v) * c v)) p = L p - R p := by
    rw [rotDeriv_exp_smul x A (hU.differentiable (by simp)) (hTest.differentiable (by simp)),
      rotDeriv_star_mul x A (hF.differentiable (by simp)) (hc.differentiable (by simp)),
      add_sub_assoc, ← Algebra.mul_smul_comm, ← mul_sub,
      ← neg_sub (rotDeriv x A U p • c p) (rotDeriv x A c p),
      mul_neg, ← sub_eq_add_neg, smul_sub]
  simpa only [L, R, smul_smul] using
    weighted_adjoint_of_sub x A hA (hExp.smul hTest) hL hR hderiv hw hwext

end SigmaModel.Bg

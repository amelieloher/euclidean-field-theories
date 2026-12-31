module

public import SigmaModel.Proofs.Point.SlowTests.Cylinder
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
public import SigmaModel.Statements.Point.Tests

/-! Centred variance and the zero-shift pairing for PointSlowTests, L7387–L7392. -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointSlow

open ModelClosable FormCalc

variable {ι : Type} {n : ℕ}

section Variance

variable (μ : Measure (Config ι n)) [IsProbabilityMeasure μ]

theorem continuous_integrable [Countable ι] {f : Config ι n → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mean of a centred continuous function under a probability law. -/
theorem centered_mean [Countable ι] {f : Config ι n → ℂ} (hf : Continuous f) :
    (∫ q, (f q - ∫ q', f q' ∂μ) ∂μ) = 0 := by
  rw [integral_sub (continuous_integrable μ hf) (integrable_const _)]
  simp

theorem var_centered [Countable ι] {f : Config ι n → ℂ} (hf : Continuous f) :
    varL2 μ (fun q => f q - ∫ q', f q' ∂μ) = varL2 μ f := by
  unfold varL2
  rw [centered_mean μ hf]
  simp

omit [IsProbabilityMeasure μ] in
theorem var_ae {f g : Config ι n → ℂ} (h : f =ᵐ[μ] g) :
    varL2 μ f = varL2 μ g := by
  unfold varL2
  rw [integral_congr_ae h]
  exact integral_congr_ae (h.mono fun _ hq => by simp only [hq])

omit [IsProbabilityMeasure μ] in
theorem invariant_ae {f g : Config ι n → ℂ} (h : f =ᵐ[μ] g)
    (hμ : ∀ A : Amb n ≃ₗᵢ[ℝ] Amb n, MeasurePreserving (rotConfig A) μ μ)
    (hg : ∀ A q, g (rotConfig A q) = g q) : IsSOInvariant μ f := by
  intro A _
  have hg' : (fun q => g (rotConfig A q)) =ᵐ[μ] g := Eventually.of_forall (hg A)
  exact ((hμ A).quasiMeasurePreserving.ae_eq_comp h).trans (hg'.trans h.symm)

/-- Variance is the second moment less the squared norm of the mean. -/
theorem variance_moment [Countable ι] {f : Config ι n → ℂ} (hf : Continuous f) :
    varL2 μ f = (∫ q, ‖f q‖ ^ 2 ∂μ) - ‖∫ q, f q ∂μ‖ ^ 2 := by
  let a := ∫ q, f q ∂μ
  have hi₁ : Integrable (fun q => ‖f q‖ ^ 2) μ :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun q => f q * star a) μ :=
    (continuous_integrable μ hf).mul_const _
  have hi₃ : Integrable (fun q => 2 * (f q * star a).re) μ :=
    (hi₂.re).const_mul _
  unfold varL2
  change (∫ q, ‖f q - a‖ ^ 2 ∂μ) = _
  simp_rw [Complex.sq_norm, Complex.normSq_sub]
  have hi₄ : Integrable (fun q => ‖f q‖ ^ 2 + ‖a‖ ^ 2) μ :=
    hi₁.add (integrable_const _)
  rw [integral_sub (by simpa only [← Complex.sq_norm] using hi₄)
    (by simpa only [starRingEnd_apply] using hi₃)]
  rw [integral_add (by simpa only [← Complex.sq_norm] using hi₁) (integrable_const _)]
  rw [integral_const_mul]
  have he : (∫ q, (f q * star a).re ∂μ) = (a * star a).re := by
    change (∫ q, Complex.reCLM (f q * star a) ∂μ) = _
    rw [Complex.reCLM.integral_comp_comm hi₂, integral_mul_const]
    rfl
  simp only [starRingEnd_apply, integral_const, probReal_univ, one_smul, he]
  have ha : (a * star a).re = Complex.normSq a := by simp [Complex.mul_re, Complex.normSq_apply]
  rw [ha]
  ring

end Variance

section Pairing

variable [Fintype ι] (μ : Measure (Config ι n)) [IsProbabilityMeasure μ]

private theorem scalar_class (F : LocalFun ι n) :
    IsClass (funCls μ F.val) (fun q => funArr (F.val q)) := by
  let f : (ι → Amb n) → ℂ := fun u => F.toFun (fun x => u x)
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u : ι → Amb n => fun x : F.sites => u x) :=
    contDiff_pi.mpr fun x => contDiff_apply ℝ (Amb n) (x : ι)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f := F.smooth.comp hs
  have hh := Bg.FiniteGap.funCls_isClass (μ := μ) (F := f) hf
  have hv : f ∘ ambient = F.val := rfl
  change IsClass (funCls μ (f ∘ ambient)) (fun q => funArr ((f ∘ ambient) q)) at hh
  rw [hv] at hh
  exact hh

private theorem scalar_inner (F G : LocalFun ι n) :
    ⟪funCls μ F.val, funCls μ G.val⟫_ℂ = ∫ q, star (F.val q) * G.val q ∂μ := by
  have h := ((Bg.FieldClass.proof ℂ ι n 0 μ).2.1 _ _ _ _
    (scalar_class μ F) (scalar_class μ G)).2
  simpa [funArr] using h

private theorem scalar_norm (F : LocalFun ι n) :
    ‖funCls μ F.val‖ ^ 2 = ∫ q, ‖F.val q‖ ^ 2 ∂μ := by
  have h := congrArg Complex.re (scalar_inner μ F F)
  rw [inner_self_eq_norm_sq_to_K] at h
  have hi : Integrable (fun q => star (F.val q) * F.val q) μ :=
    ((continuous_val F).star.mul (continuous_val F)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (↑‖funCls μ F.val‖ ^ 2 : ℂ).re = Complex.reCLM _ at h
  rw [← Complex.reCLM.integral_comp_comm hi] at h
  have h' : ‖funCls μ F.val‖ ^ 2 = ∫ q, Complex.reCLM (star (F.val q) * F.val q) ∂μ := by
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h
  refine h'.trans (integral_congr_ae (.of_forall fun q => ?_))
  change (star (F.val q) * F.val q).re = ‖F.val q‖ ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- The zero-shift covariance lower bound implies a variance lower bound. -/
theorem variance_of_pairing (F G : LocalFun ι n) (c : ℝ) (hc : 0 < c)
    (hF : ∫ q, F.val q ∂μ = 0) (hG : (∫ q, ‖G.val q‖ ^ 2 ∂μ) ≤ 1)
    (hp : c ≤ (massPairing μ 0 (funCls μ G.val) (funCls μ F.val)).re) :
    c ^ 2 ≤ varL2 μ F.val := by
  classical
  let one : LocalFun ι n := ⟨∅, fun _ => 1, contDiff_const⟩
  have ho : one.val = fun _ => 1 := rfl
  have hzero : ⟪funCls μ (fun _ => (1 : ℂ)), funCls μ F.val⟫_ℂ = 0 := by
    rw [← ho, scalar_inner]
    simpa [ho] using hF
  simp only [massPairing, lt_irrefl, ite_false, hzero, mul_zero, sub_zero] at hp
  have hnorm : ‖funCls μ G.val‖ ≤ 1 := by
    have h := scalar_norm μ G
    nlinarith [norm_nonneg (funCls μ G.val)]
  have hcF : c ≤ ‖funCls μ F.val‖ :=
    hp.trans ((Complex.re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hnorm) (norm_nonneg (funCls μ F.val))])))
  unfold varL2
  rw [hF]
  simp only [sub_zero, ← scalar_norm]
  nlinarith [sq_nonneg (‖funCls μ F.val‖ - c)]

end Pairing

end SigmaModel.PointSlow

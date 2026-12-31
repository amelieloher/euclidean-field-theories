module

public import YMFlow.M3.Proofs.Kernels.FTH2

/-!
# l.kernels, helper: the cut-off radial transforms

`H₁(d) = ∫ χ̃|k|^{-2}e^{ik·d} = 4π²/|d|² + S^{-4,1}` and
`H₂(d) = ∫ χ̃|k|^{-4}(e^{ik·d} - χ̃) = -π² log|d|² + const + S^{-2,1}`: split
`χ̃ = χ̃(1-g) + g - (1-χ̃)g` (`g = e^{-|k|²}`): x.extension, the explicit Gaussian transforms, rapid decay.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Real

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

/-- `H₁(d) = ∫ χ̃|k|^{-2}e^{ik·d} dk`. -/
def H1 (χ : ℝ → ℝ) (d : Dir → ℝ) : ℂ := ∫ k, ((chiT χ k * (esq k)⁻¹ : ℝ) : ℂ) * ek d k

/-- `H₂(d) = ∫ χ̃|k|^{-4}(e^{ik·d} - χ̃) dk`. -/
def H2 (χ : ℝ → ℝ) (d : Dir → ℝ) : ℂ :=
  ∫ k, ((chiT χ k * ((esq k)⁻¹ * (esq k)⁻¹) : ℝ) : ℂ) * (ek d k - chiT χ k)

lemma H1_eq (hE : M3.Extension.Stmt) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {d : Dir → ℝ} (hd : d ≠ 0) :
    H1 χ d = ((2 * π) ^ 4 : ℝ) • M3.Extension.fourierExt χ 0 (sig1 χ) d + (gam1 d : ℂ) -
      ftC (phiS χ 1) d := by
  obtain ⟨hint, -, -⟩ := ext_app hE hχ (a := 0) (by norm_num) (isSy_sig1 hχ) (fun k hk => sig1_eq_zero hχ hk)
  have i1 := integrable_ext_mul (a := 0) (by norm_num) hint d
  have i2 := integrable_gs1 d
  have i3 : Integrable fun k => ek d k * phiS χ 1 k := by
    simpa only [mul_comm] using (rapid_phiS hχ 1).integrable_mul_ek d
  have e : ∀ k, ((chiT χ k * (esq k)⁻¹ : ℝ) : ℂ) * ek d k = sig1 χ k * ek d k +
      ((Real.exp (-esq k) * (esq k)⁻¹ : ℝ) : ℂ) * ek d k - ek d k * phiS χ 1 k := fun k => by
    simp only [sig1, phiS]; push_cast; ring
  have i12 : Integrable fun k => sig1 χ k * ek d k + ((Real.exp (-esq k) * (esq k)⁻¹ : ℝ) : ℂ) * ek d k :=
    i1.add i2
  rw [H1, integral_congr_ae (ae_of_all _ e), integral_sub i12 i3, integral_add i1 i2,
    integral_eq_fourierExt χ (a := 0) (by norm_num), ft_s1 hd]
  rfl

/-- **`H₁ - 4π²|d|^{-2} ∈ S^{-4,1}`.** -/
theorem isCl_H1 (hE : M3.Extension.Stmt) {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    IsCl (-4) 1 fun d => H1 χ d - ((4 * π ^ 2 * (esq d)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨-, -, hcl⟩ := ext_app hE hχ (a := 0) (by norm_num) (isSy_sig1 hχ) (fun k hk => sig1_eq_zero hχ hk)
  rw [Nat.cast_zero, zero_sub] at hcl
  have h := ((hcl.const_smul ((2 * π) ^ 4)).add (((isCl_gam1 (-4)).clm Complex.ofRealCLM).mono le_rfl
    (Nat.zero_le 1))).sub (((rapid_phiS hχ 1).isCl (-4)).mono le_rfl (Nat.zero_le 1))
  refine h.congr fun d hd => ?_
  have hd0 : d ≠ 0 := fun h => by
    have := pos_of_Uo hd; rw [h, norm_zero] at this; exact lt_irrefl _ this
  simp only [H1_eq hE hχ hd0, Complex.ofRealCLM_apply]
  push_cast
  ring

/-- The constant of `H₂`. -/
def cH2 (χ : ℝ → ℝ) : ℂ :=
  -(∫ k, (chiT χ k : ℂ) * sig2 χ k) + (∫ k, phiS χ 2 k) + ∫ k, (chiT χ k : ℂ) * phiS χ 2 k

lemma H2_eq (hE : M3.Extension.Stmt) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {d : Dir → ℝ} (hd : d ≠ 0) :
    H2 χ d = ((2 * π) ^ 4 : ℝ) • M3.Extension.fourierExt χ 2 (sig2 χ) d + (gam2 d : ℂ) -
      ftC (phiS χ 2) d + cH2 χ := by
  obtain ⟨hint, -, -⟩ := ext_app hE hχ (a := 2) (by norm_num) (isSy_sig2 hχ) (fun k hk => sig2_eq_zero hχ hk)
  have j1 := integrable_ext_mul (a := 2) (by norm_num) hint d
  have j0 : Integrable (sig2 χ) := by
    have := integrable_ext_mul (a := 2) (by norm_num) hint 0
    refine this.congr (ae_of_all _ fun k => ?_)
    simp [ek, M3.Extension.kdot]
  have j2 := integrable_mul_bdd j0 (continuous_chiTC hχ) (norm_chiTC_le hχ)
  have j3 := integrable_gs2 d
  have j4 : Integrable fun k => ek d k * phiS χ 2 k := by
    simpa only [mul_comm] using (rapid_phiS hχ 2).integrable_mul_ek d
  have j5 := (rapid_phiS hχ 2).integrable
  have j6 := integrable_mul_bdd j5 (continuous_chiTC hχ) (norm_chiTC_le hχ)
  set f1 := fun k => sig2 χ k * ek d k
  set f2 := fun k => (chiT χ k : ℂ) * sig2 χ k
  set f3 := fun k => ((Real.exp (-esq k) * ((esq k) ^ 2)⁻¹ : ℝ) : ℂ) * (ek d k - 1)
  set f4 := fun k => ek d k * phiS χ 2 k
  set f5 := phiS χ 2
  set f6 := fun k => (chiT χ k : ℂ) * phiS χ 2 k
  have e : ∀ k, ((chiT χ k * ((esq k)⁻¹ * (esq k)⁻¹) : ℝ) : ℂ) * (ek d k - chiT χ k) =
      f1 k - f2 k + f3 k - f4 k + f5 k + f6 k := fun k => by
    simp only [f1, f2, f3, f4, f5, f6, sig2, phiS]; push_cast; ring
  have i12 : Integrable fun k => f1 k - f2 k := j1.sub j2
  have i123 : Integrable fun k => f1 k - f2 k + f3 k := i12.add j3
  have i1234 : Integrable fun k => f1 k - f2 k + f3 k - f4 k := i123.sub j4
  have i12345 : Integrable fun k => f1 k - f2 k + f3 k - f4 k + f5 k := i1234.add j5
  rw [H2, integral_congr_ae (ae_of_all _ e), integral_add i12345 j6, integral_add i1234 j5,
    integral_sub i123 j4, integral_add i12 j3, integral_sub j1 j2,
    integral_eq_fourierExt χ (a := 2) (by norm_num), ft_s2 hd, cH2]
  simp only [f2, f4, f5, f6, ftC]
  ring

/-- **`H₂ + π² log|d|² - const ∈ S^{-2,1}`.** -/
theorem isCl_H2 (hE : M3.Extension.Stmt) {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    IsCl (-2) 1 fun d => H2 χ d + ((π ^ 2 * Real.log (esq d) : ℝ) : ℂ) -
      (((π ^ 2 * (1 + Real.log 4 - cEin)) : ℝ) + cH2 χ) := by
  obtain ⟨-, -, hcl⟩ := ext_app hE hχ (a := 2) (by norm_num) (isSy_sig2 hχ) (fun k hk => sig2_eq_zero hχ hk)
  rw [show ((2 : ℕ) : ℝ) - 4 = -2 by norm_num] at hcl
  have h := ((hcl.const_smul ((2 * π) ^ 4)).add ((isCl_gam2.clm Complex.ofRealCLM).mono le_rfl
    (Nat.zero_le 1))).sub (((rapid_phiS hχ 2).isCl (-2)).mono le_rfl (Nat.zero_le 1))
  refine h.congr fun d hd => ?_
  have hd0 : d ≠ 0 := fun h => by
    have := pos_of_Uo hd; rw [h, norm_zero] at this; exact lt_irrefl _ this
  simp only [H2_eq hE hχ hd0, Complex.ofRealCLM_apply]
  push_cast
  ring

end YMFlow.M3.Proofs.Kernels

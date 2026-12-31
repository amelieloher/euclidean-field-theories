module

public import YMFlow.M2.Proofs.Polynomials.S2Pt
public import YMFlow.M2.Proofs.Polynomials.S2Scale
public import YMFlow.M2.Proofs.Polynomials.PolyL2
public import YMFlow.Lib.Poly.PC1
public import YMFlow.M2.Proofs.Polynomials.HalfData

/-!
# Polynomials, helper (Step 2): Gaussian `L²` bounds at the argument of `f^ϑ`

The kernels `Q₀ = br_{e₁α}`, `Q₁ = ∂_{e,a}Q₀`, `Q₂ = ∂_{e',c}Q₁` of the polynomial factors, their coefficient sums,
their Gaussian `L²` norms at `ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2}Z` (the law `N(A_ϑ, (1-ϑ²)Γ)`, `PolyL2`), and the
Cauchy-Schwarz inequality for a polynomial times the size of a derivative of `𝓡`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MvPolynomial MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The coefficient sum of a polynomial of degree at most `D`. -/
def cs (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (D + 1), ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |Q a s|

theorem cs_nonneg (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) : 0 ≤ cs Q D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The bracket kernel `Q₀` of the term `k`. -/
def Q0 (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (k : TIdx Lf N) : MFam (Link (Torus Lf)) (Link (Torus Lc)) N :=
  MFam.bracket Γ J P k.1 k.2.2

/-- Its derivative at `(e, a)`. -/
def Q1 (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (k : TIdx Lf N) (e : Link (Torus Lf)) (a : LieIdx N) :
    MFam (Link (Torus Lf)) (Link (Torus Lc)) N :=
  MFam.dfine (Q0 Γ J P k) e a

/-- Its second derivative. -/
def Q2 (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (k : TIdx Lf N) (e : Link (Torus Lf)) (a : LieIdx N)
    (e' : Link (Torus Lf)) (c : LieIdx N) : MFam (Link (Torus Lf)) (Link (Torus Lc)) N :=
  MFam.dfine (Q1 Γ J P k e a) e' c

section Deg

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}

theorem Q0_degLE (hP : P.DegLE d) (k : TIdx Lf N) : (Q0 Γ J P k).DegLE d :=
  YMFlow.Lib.Poly.degLE_mono (YMFlow.Lib.Poly.bracket_degLE Γ J hP k.1 k.2.2) (Nat.sub_le d 1)

theorem Q1_degLE (hP : P.DegLE d) (k : TIdx Lf N) (e : Link (Torus Lf)) (a : LieIdx N) :
    (Q1 Γ J P k e a).DegLE d :=
  YMFlow.Lib.Poly.degLE_mono (YMFlow.Lib.Poly.dfine_degLE (Q0_degLE hP k) e a) (Nat.sub_le d 1)

theorem evq_polyF (B : Field (Torus Lc) (Lie N)) (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ)
    (Y : Field (Torus Lf) (Lie N)) :
    evq B (YMFlow.Lib.Gaussian.polyF Q D) Y = M2.PolyBridge.polyFn Q D Y B :=
  (YMFlow.Lib.Poly.polyFn_eq Q D Y B).symm

theorem pK_eq (B : Field (Torus Lc) (Lie N)) (k : TIdx Lf N) (Y : Field (Torus Lf) (Lie N)) :
    pK Γ J P d B k Y = M2.PolyBridge.polyFn (Q0 Γ J P k) d Y B := by
  rw [pK, YMFlow.Lib.Poly.brP, ← evq_polyF]
  rfl

theorem evq_d1 (hP : P.DegLE d) (B : Field (Torus Lc) (Lie N)) (k : TIdx Lf N) (e : Link (Torus Lf))
    (a : LieIdx N) (Y : Field (Torus Lf) (Lie N)) :
    evq B (pderiv (Sum.inl e, a) (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2)) Y =
      M2.PolyBridge.polyFn (Q1 Γ J P k e a) d Y B := by
  have h0 := YMFlow.Lib.Poly.polyF_succ_of_degLE (Q0_degLE (Γ := Γ) (J := J) hP k)
  simp only [Q0] at h0
  rw [YMFlow.Lib.Poly.brP, ← h0, ← YMFlow.Lib.Poly.polyF_dfine, evq_polyF]
  rfl

theorem evq_d2 (hP : P.DegLE d) (B : Field (Torus Lc) (Lie N)) (k : TIdx Lf N) (e : Link (Torus Lf))
    (a : LieIdx N) (e' : Link (Torus Lf)) (c : LieIdx N) (Y : Field (Torus Lf) (Lie N)) :
    evq B (pderiv (Sum.inl e', c) (pderiv (Sum.inl e, a) (YMFlow.Lib.Poly.brP Γ J P d k.1 k.2.2))) Y =
      M2.PolyBridge.polyFn (Q2 Γ J P k e a e' c) d Y B := by
  have h0 := YMFlow.Lib.Poly.polyF_succ_of_degLE (Q0_degLE (Γ := Γ) (J := J) hP k)
  have h1 := YMFlow.Lib.Poly.polyF_succ_of_degLE (Q1_degLE (Γ := Γ) (J := J) hP k e a)
  simp only [Q0, Q1] at h0 h1
  rw [YMFlow.Lib.Poly.brP, ← h0, ← YMFlow.Lib.Poly.polyF_dfine, ← h1, ← YMFlow.Lib.Poly.polyF_dfine, evq_polyF]
  rfl

/-- The coefficient sums of the derivatives (the library `sum_tot_dfine_le` at the rate `0`). -/
theorem sum_cs_dfine_le {Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} (hQ : Q.DegLE d) :
    ∑ x : Link (Torus Lf), ∑ α : LieIdx N, cs (MFam.dfine Q x α) d ≤ (d + 1) * cs Q d := by
  set pos := M2.posAllT 1 Lc Lf
  have hnrm : ∀ {k : ℕ} (F : (Fin k → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N) → ℝ) (ρ0 : ℕ),
      YMFlow.Lib.Poly.nrm pos ∅ 0 ρ0 F = ∑ s, |F s| := fun F ρ0 => by
    simp [YMFlow.Lib.Poly.nrm]
  have htot : ∀ (F : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (ρ0 : ℕ),
      YMFlow.Lib.Poly.tot pos ∅ 0 ρ0 F d = cs F d := fun F ρ0 => by
    unfold YMFlow.Lib.Poly.tot cs
    simp only [hnrm]
  have h := YMFlow.Lib.Poly.sum_tot_dfine_le (pos := pos) (Ys := ∅) 0 hQ
  simp only [htot] at h
  exact h

end Deg

/-! ## Measurability -/

theorem continuous_dirDeriv {j : ℕ} {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ j R)
    (es : Fin j → Link (Torus Lf)) (Xs : Fin j → Lie N) : Continuous fun Y => dirDeriv R Y es Xs := by
  simp_rw [dirDeriv_eq_iteratedFDeriv hR]
  exact (continuous_eval_const _).comp (hR.continuous_iteratedFDeriv le_rfl)

theorem measurable_cdm {j : ℕ} {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ j R)
    (es : Fin j → Link (Torus Lf)) : Measurable fun Y => cdm R Y es := by
  unfold cdm coordDerivMax
  refine Measurable.iSup fun as => ?_
  exact (continuous_dirDeriv hR es _).nnnorm.measurable.coe_nnreal_ennreal

theorem continuous_thetaArg (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) :
    Continuous fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) => thetaArg J ϑ A B (fieldOfCoord x) := by
  unfold thetaArg
  exact continuous_const.add ((continuous_const_smul (Real.sqrt (1 - ϑ ^ 2))).comp
    YMFlow.Lib.Gaussian.continuous_fieldOfCoord)

/-! ## Cauchy-Schwarz -/

theorem lintegral_mul_le_L2 {α : Type} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg

/-- **The Gaussian `L²` norm of a polynomial at the argument of `f^ϑ`.** -/
theorem L2_polyFn_thetaArg {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (e₀ : Link (Torus Lf))
    (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ)
    {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ e, ‖shiftT J ϑ A B e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ) :
    (∫⁻ x, ‖M2.PolyBridge.polyFn Q D (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ ^ (2 : ℝ)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((1 + ρ + σ * gam D) ^ D * cs Q D) := by
  have hm : Measurable fun Y : Field (Torus Lf) (Lie N) => ‖M2.PolyBridge.polyFn Q D Y B‖ₑ ^ (2 : ℝ) := by
    refine (Measurable.pow_const ?_ _)
    exact ((continuous_polyFn Q D).comp (continuous_id.prodMk continuous_const)).enorm.measurable
  rw [lintegral_thetaArg J hϑ A B hΓ hm]
  have hS' := posSemidef_scale (ϑ := ϑ) hΓ hϑ
  have hσ' : ∀ i, Real.sqrt (((1 - ϑ ^ 2) • covMatT (N := N) Γ) i i) ≤ σ := fun i =>
    (Real.sqrt_le_sqrt (diag_scale_le (fun j => hΓ.diag_nonneg) hϑ i)).trans (hσ i)
  have h := eLpNorm_polyEvalT_le e₀ Q D hS' hσ0 hσ' hρ hA hB
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)] at h
  simpa [cs, M2.PolyBridge.polyFn] using h

/-- **A polynomial times the size of a derivative of `𝓡`**, by Cauchy-Schwarz. -/
theorem lintegral_poly_cdm_le {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (e₀ : Link (Torus Lf))
    (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ)
    {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : ∀ e, ‖shiftT J ϑ A B e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ)
    {j : ℕ} {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ j R) (es : Fin j → Link (Torus Lf)) {t : ℝ≥0∞}
    (ht : (∫⁻ x, cdm R (thetaArg J ϑ A B (fieldOfCoord x)) es ^ (2 : ℝ)
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) ^ (1 / 2 : ℝ) ≤ t) :
    ∫⁻ x, ‖M2.PolyBridge.polyFn Q D (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ *
        cdm R (thetaArg J ϑ A B (fieldOfCoord x)) es ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) ≤
      ENNReal.ofReal ((1 + ρ + σ * gam D) ^ D * cs Q D) * t := by
  have hc := continuous_thetaArg J ϑ A B
  refine (lintegral_mul_le_L2 _ ?_ ?_).trans
    (mul_le_mul' (L2_polyFn_thetaArg hΓ J e₀ Q D hϑ hσ0 hσ hρ hA hB) ht)
  · exact ((continuous_polyFn Q D).comp (hc.prodMk continuous_const)).enorm.measurable.aemeasurable
  · exact ((measurable_cdm hR es).comp hc.measurable).aemeasurable

end YMFlow.M2.Proofs.Polynomials

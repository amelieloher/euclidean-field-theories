module

public import YMFlow.M2.Proofs.Polynomials.S2Gauss

/-!
# Polynomials, helper (Step 2): the Gaussian expectations of `|∂_e𝓜_𝓡f|` and `|D_{e'}∂_e𝓜_𝓡f|`

At the argument `ϑA + (1-ϑ)JB + (1-ϑ²)^{1/2}Z` of `f^ϑ`: the pointwise bounds of `S2Pt`, integrated term by term,
with Cauchy-Schwarz in each product (`S2Gauss`). The sizes of the derivatives of `𝓡` enter through their `L²`
norms `L2c`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MvPolynomial MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The Gaussian `L²` norm of the size of a derivative of `𝓡` at the argument of `f^ϑ`. -/
def L2c (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (R : Field (Torus Lf) (Lie N) → ℝ) {j : ℕ}
    (es : Fin j → Link (Torus Lf)) : ℝ≥0∞ :=
  (∫⁻ x, cdm R (thetaArg J ϑ A B (fieldOfCoord x)) es ^ (2 : ℝ)
    ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) ^ (1 / 2 : ℝ)

/-- The constant of the polynomial `L²` norms. -/
def Tp (ρ σ : ℝ) (d : ℕ) : ℝ := (1 + ρ + σ * gam d) ^ d

theorem Tp_nonneg {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (d : ℕ) : 0 ≤ Tp ρ σ d := by
  have := gam_nonneg d
  unfold Tp
  positivity

theorem measurable_pm (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (Q : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) :
    Measurable fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      ‖M2.PolyBridge.polyFn Q D (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ :=
  ((continuous_polyFn Q D).comp ((continuous_thetaArg J ϑ A B).prodMk continuous_const)).enorm.measurable

theorem measurable_cm (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) {R : Field (Torus Lf) (Lie N) → ℝ} {j : ℕ} (hR : ContDiff ℝ j R) (es : Fin j → Link (Torus Lf)) :
    Measurable fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      cdm R (thetaArg J ϑ A B (fieldOfCoord x)) es :=
  (measurable_cdm hR es).comp (continuous_thetaArg J ϑ A B).measurable

theorem lintegral_sum_eq {α ι : Type} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ :=
  lintegral_finsetSum' s fun i _ => (hf i).aemeasurable

section Int

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
  (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ}
  (hP : P.DegLE d) {R : Field (Torus Lf) (Lie N) → ℝ} {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
  {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ)
  {A : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ)
  (hA : ∀ e, ‖shiftT J ϑ A B e‖ ≤ ρ) (hB : ∀ f, ‖B f‖ ≤ ρ)

include hΓ hP hϑ hσ0 hσ hρ hA hB

/-- **`E|∂_e𝓜_𝓡f|` at the argument of `f^ϑ`.** -/
theorem lintegral_coordGrad_le (hR : ContDiff ℝ 2 R) (e : Link (Torus Lf)) {T : ℝ≥0∞}
    {Dk : Link (Torus Lf) → ℝ≥0∞} (hT : ∀ e₂, L2c Γ J ϑ A B R ![e₂] ≤ T)
    (hDk : ∀ e₂, L2c Γ J ϑ A B R ![e₂, e] ≤ Dk e₂) :
    ∫⁻ x, ‖coordGrad (Gsum Γ J P d B R) (thetaArg J ϑ A B (fieldOfCoord x)) e‖ₑ
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) ≤
      ∑ a, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (ENNReal.ofReal (Tp ρ σ d * cs (Q1 Γ J P k e a) d) * T +
          ENNReal.ofReal (Tp ρ σ d * cs (Q0 Γ J P k) d) * Dk k.2.1) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (covMatT (N := N) Γ)
  have hpt : ∀ x, ‖coordGrad (Gsum Γ J P d B R) (thetaArg J ϑ A B (fieldOfCoord x)) e‖ₑ ≤
      ∑ a, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (‖M2.PolyBridge.polyFn (Q1 Γ J P k e a) d (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ *
            cdm R (thetaArg J ϑ A B (fieldOfCoord x)) ![k.2.1] +
          ‖M2.PolyBridge.polyFn (Q0 Γ J P k) d (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ *
            cdm R (thetaArg J ϑ A B (fieldOfCoord x)) ![k.2.1, e]) := fun x => by
    have h := enorm_coordGrad_Gsum_le Γ J P d B hR (thetaArg J ϑ A B (fieldOfCoord x)) e
    simp only [evq_d1 hP, pK_eq] at h
    exact h
  have hm1 := measurable_cm J ϑ A B (hR.of_le (by norm_num) : ContDiff ℝ 1 R)
  have hm2 := measurable_cm J ϑ A B hR
  have hpm := measurable_pm J ϑ A B
  have hmk : ∀ (a : LieIdx N) (k : TIdx Lf N), Measurable fun x =>
      ‖M2.PolyBridge.polyFn (Q1 Γ J P k e a) d (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ *
          cdm R (thetaArg J ϑ A B (fieldOfCoord x)) ![k.2.1] +
        ‖M2.PolyBridge.polyFn (Q0 Γ J P k) d (thetaArg J ϑ A B (fieldOfCoord x)) B‖ₑ *
          cdm R (thetaArg J ϑ A B (fieldOfCoord x)) ![k.2.1, e] :=
    fun a k => ((hpm _ d).mul (hm1 _)).add ((hpm _ d).mul (hm2 _))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_sum_eq]
  swap
  · exact fun a => Finset.measurable_sum _ fun k _ => measurable_const.mul (hmk a k)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [lintegral_sum_eq]
  swap
  · exact fun k => measurable_const.mul (hmk a k)
  refine Finset.sum_le_sum fun k _ => ?_
  rw [lintegral_const_mul _ (hmk a k), lintegral_add_left]
  · refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
    · exact lintegral_poly_cdm_le hΓ J e _ d hϑ hσ0 hσ hρ hA hB (hR.of_le (by norm_num)) _ (hT k.2.1)
    · exact lintegral_poly_cdm_le hΓ J e _ d hϑ hσ0 hσ hρ hA hB hR _ (hDk k.2.1)
  · exact (hpm _ d).mul (hm1 _)

/-- **`E|D_{e'}∂_e𝓜_𝓡f|` at the argument of `f^ϑ`.** -/
theorem lintegral_fderiv_coordGrad_le (hR : ContDiff ℝ 3 R) (e e' : Link (Torus Lf)) {T : ℝ≥0∞}
    {Dk : Link (Torus Lf) → ℝ≥0∞} (hT1 : ∀ e₂, L2c Γ J ϑ A B R ![e₂] ≤ T)
    (hT2 : ∀ e₂ e₃, L2c Γ J ϑ A B R ![e₂, e₃] ≤ T)
    (hDk : ∀ e₂, L2c Γ J ϑ A B R ![e₂, e] ≤ Dk e₂) (hDk' : ∀ e₂, L2c Γ J ϑ A B R ![e₂, e, e'] ≤ Dk e₂) :
    ∫⁻ x, ‖fderiv ℝ (fun X : Lie N => coordGrad (Gsum Γ J P d B R)
        (thetaArg J ϑ A B (fieldOfCoord x) + atLink e' X) e) 0‖ₑ
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) ≤
      ∑ a, ∑ c, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (ENNReal.ofReal (Tp ρ σ d * cs (Q0 Γ J P k) d) * Dk k.2.1 +
          ENNReal.ofReal (Tp ρ σ d * cs (Q1 Γ J P k e' c) d) * Dk k.2.1 +
          (ENNReal.ofReal (Tp ρ σ d * cs (Q2 Γ J P k e a e' c) d) * T +
            ENNReal.ofReal (Tp ρ σ d * cs (Q1 Γ J P k e a) d) * T)) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (covMatT (N := N) Γ)
  set th := fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) => thetaArg J ϑ A B (fieldOfCoord x)
  have hpt : ∀ x, ‖fderiv ℝ (fun X : Lie N => coordGrad (Gsum Γ J P d B R) (th x + atLink e' X) e) 0‖ₑ ≤
      ∑ a, ∑ c, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (‖M2.PolyBridge.polyFn (Q0 Γ J P k) d (th x) B‖ₑ * cdm R (th x) ![k.2.1, e, e'] +
          ‖M2.PolyBridge.polyFn (Q1 Γ J P k e' c) d (th x) B‖ₑ * cdm R (th x) ![k.2.1, e] +
          (‖M2.PolyBridge.polyFn (Q2 Γ J P k e a e' c) d (th x) B‖ₑ * cdm R (th x) ![k.2.1] +
            ‖M2.PolyBridge.polyFn (Q1 Γ J P k e a) d (th x) B‖ₑ * cdm R (th x) ![k.2.1, e'])) := fun x => by
    have h := enorm_fderiv_coordGrad_Gsum_le Γ J P d B hR (th x) e e'
    simp only [evq_d1 hP, evq_d2 hP, pK_eq] at h
    refine h.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (cdm R (th x) ![k.2.1]), mul_comm (cdm R (th x) ![k.2.1, e'])]
  have hm1 := measurable_cm J ϑ A B (hR.of_le (by norm_num) : ContDiff ℝ 1 R)
  have hm2 := measurable_cm J ϑ A B (hR.of_le (by norm_num) : ContDiff ℝ 2 R)
  have hm3 := measurable_cm J ϑ A B hR
  have hpm := measurable_pm J ϑ A B
  have hmk : ∀ (a c : LieIdx N) (k : TIdx Lf N), Measurable fun x =>
      ‖M2.PolyBridge.polyFn (Q0 Γ J P k) d (th x) B‖ₑ * cdm R (th x) ![k.2.1, e, e'] +
          ‖M2.PolyBridge.polyFn (Q1 Γ J P k e' c) d (th x) B‖ₑ * cdm R (th x) ![k.2.1, e] +
          (‖M2.PolyBridge.polyFn (Q2 Γ J P k e a e' c) d (th x) B‖ₑ * cdm R (th x) ![k.2.1] +
            ‖M2.PolyBridge.polyFn (Q1 Γ J P k e a) d (th x) B‖ₑ * cdm R (th x) ![k.2.1, e']) :=
    fun a c k => (((hpm _ d).mul (hm3 _)).add ((hpm _ d).mul (hm2 _))).add
      (((hpm _ d).mul (hm1 _)).add ((hpm _ d).mul (hm2 _)))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_sum_eq]
  swap
  · exact fun a => Finset.measurable_sum _ fun c _ => Finset.measurable_sum _
      fun k _ => measurable_const.mul (hmk a c k)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [lintegral_sum_eq]
  swap
  · exact fun c => Finset.measurable_sum _ fun k _ => measurable_const.mul (hmk a c k)
  refine Finset.sum_le_sum fun c _ => ?_
  rw [lintegral_sum_eq]
  swap
  · exact fun k => measurable_const.mul (hmk a c k)
  refine Finset.sum_le_sum fun k _ => ?_
  have hR1 : ContDiff ℝ 1 R := hR.of_le (by norm_num)
  have hR2 : ContDiff ℝ 2 R := hR.of_le (by norm_num)
  rw [lintegral_const_mul _ (hmk a c k), lintegral_add_left, lintegral_add_left, lintegral_add_left]
  · refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_))
    · exact lintegral_poly_cdm_le hΓ J e _ d hϑ hσ0 hσ hρ hA hB hR _ (hDk' k.2.1)
    · exact lintegral_poly_cdm_le hΓ J e _ d hϑ hσ0 hσ hρ hA hB hR2 _ (hDk k.2.1)
    · exact lintegral_poly_cdm_le hΓ J e _ d hϑ hσ0 hσ hρ hA hB hR1 _ (hT1 k.2.1)
    · exact lintegral_poly_cdm_le hΓ J e _ d hϑ hσ0 hσ hρ hA hB hR2 _ (hT2 k.2.1 e')
  all_goals first
    | exact ((hpm _ d).mul (hm3 _)).add ((hpm _ d).mul (hm2 _))
    | exact (hpm _ d).mul (hm3 _)
    | exact (hpm _ d).mul (hm1 _)

end Int

end YMFlow.M2.Proofs.Polynomials

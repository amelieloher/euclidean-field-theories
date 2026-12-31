module

public import YMFlow.M2.Proofs.Polynomials.PolyL2
public import YMFlow.M2.Proofs.Polynomials.RDeriv
public import YMFlow.Lib.Poly.Poly04
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.M2.Proofs.Polynomials.Meas
public import YMFlow.Lib.Misc.Misc11

/-!
# The Gaussian expectation of `𝓜_G f` for a polynomial `f`

`|E[𝓜_G f(A₀ + Z, B)]| ≤ R_Γ · dim · τ · (1 + ρ + σγ_d)^d · Σ_{e,α,a,s} |f_{[e]}|`: Cauchy–Schwarz in each
term `Γ(e,e') ⟨f_{[e]}, ∂_{e'}G⟩`, the Gaussian `L²` norm of the polynomial `f_{[e]}` (`PolyL2`), and a bound `τ`
of the `L²` norms of the first derivatives of `G` (in the paper l.gaussaverage).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Polynomials

variable {N : ℕ} {Lc Lf : ℕ+}

/-- `|∂_eG| ≤ dim · max_a |∂_{e,u_a}G|`. -/
theorem enorm_coordGrad_le {G : Field (Torus Lf) (Lie N) → ℝ} (hG : Differentiable ℝ G)
    (A : Field (Torus Lf) (Lie N)) (e : Link (Torus Lf)) :
    ‖coordGrad G A e‖ₑ ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) *
      coordDerivMax (fun Xs => dirDeriv G A (Fin.cons e Fin.elim0 : Fin 1 → Link (Torus Lf)) Xs) := by
  have h1 : ‖coordGrad G A e‖ₑ ≤ ∑ a : LieIdx N, ‖inner ℝ (lieBasis N a) (coordGrad G A e)‖ₑ := by
    rw [← ofReal_norm]
    simp_rw [Real.enorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal (YMFlow.Lib.SUChart.norm_le_sum_inner _)
  have h2 : ∀ a : LieIdx N, ‖inner ℝ (lieBasis N a) (coordGrad G A e)‖ₑ ≤
      coordDerivMax (fun Xs => dirDeriv G A (Fin.cons e Fin.elim0 : Fin 1 → Link (Torus Lf)) Xs) := fun a => by
    rw [inner_coordGrad_eq_dirDeriv hG]
    exact YMFlow.Lib.Gaussian.le_coordDerivMax _ (fun _ => a)
  refine h1.trans ((Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_))
  simp [Finset.sum_const, nsmul_eq_mul]

/-- `|f_{[e]}| ≤ Σ_α |(f_{[e]})_α|` for a polynomial `f`, the components being polynomials. -/
theorem norm_fBracket_poly_le {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D) (e : Link (Torus Lf))
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    ‖fBracket Γ J (M2.PolyBridge.polyFn P D) e A B‖ ≤
      ∑ α : LieIdx N, |M2.polyEvalT (MFam.bracket Γ J P e α) D (Sum.elim A B)| := by
  rw [YMFlow.Lib.Poly.fBracket_poly Γ hΓ hsym J hP e A B]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_smul, (lieBasis N).orthonormal.1 α, mul_one, Real.norm_eq_abs, YMFlow.Lib.Gaussian.polyEvalT_eq]
  rfl

/-- `|𝓜_G f| ≤ Σ_{e,e'} |Γ(e,e')| |f_{[e]}| |∂_{e'}G|`. -/
theorem enorm_MG_le (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (G f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) :
    ‖MG Γ J G f A B‖ₑ ≤ ∑ e, ∑ e', ENNReal.ofReal |Γ e e'| *
      (‖fBracket Γ J f e A B‖ₑ * ‖coordGrad (fun A' => G A' B) A e'‖ₑ) := by
  have h : |MG Γ J G f A B| ≤ ∑ e, ∑ e', |Γ e e'| *
      (‖fBracket Γ J f e A B‖ * ‖coordGrad (fun A' => G A' B) A e'‖) := by
    unfold MG
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun e' _ => by positivity]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun e' _ => by positivity]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

theorem continuous_fBracket_poly {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D) (e : Link (Torus Lf))
    (A₀ : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    Continuous fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      fBracket Γ J (M2.PolyBridge.polyFn P D) e (A₀ + fieldOfCoord x) B := by
  have hp : ∀ α, Continuous fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      M2.polyEvalT (MFam.bracket Γ J P e α) D (Sum.elim (A₀ + fieldOfCoord x) B) := fun α =>
    continuous_polyEvalT _ _ fun k => by
      rcases k with e' | f
      · exact (continuous_const.add (continuous_apply e' |>.comp YMFlow.Lib.Gaussian.continuous_fieldOfCoord))
      · exact continuous_const
  simp_rw [YMFlow.Lib.Poly.fBracket_poly Γ hΓ hsym J hP e]
  refine continuous_finsetSum _ fun α _ => ?_
  have h := (hp α).smul (continuous_const (y := lieBasis N α))
  convert h using 2 with x
  rw [Pi.smul_apply', YMFlow.Lib.Gaussian.polyEvalT_eq]
  rfl

/-- **The Gaussian `L²` norm of `f_{[e]}`** for a polynomial `f`. -/
theorem lintegral_fBracket_sq_le {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D) (e e₀ : Link (Torus Lf))
    {S : Matrix (Link (Torus Lf) × LieIdx N) (Link (Torus Lf) × LieIdx N) ℝ} (hS : S.PosSemidef) {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (S i i) ≤ σ)
    {A₀ : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A₀ e‖ ≤ ρ)
    (hB : ∀ f, ‖B f‖ ≤ ρ) :
    (∫⁻ x, ‖fBracket Γ J (M2.PolyBridge.polyFn P D) e (A₀ + fieldOfCoord x) B‖ₑ ^ (2 : ℝ)
        ∂(multivariateGaussian 0 S)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((1 + ρ + σ * gam D) ^ D * ∑ α : LieIdx N, ∑ a ∈ Finset.range (D + 1),
        ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |MFam.bracket Γ J P e α a s|) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) S
  have heq : (∫⁻ x, ‖fBracket Γ J (M2.PolyBridge.polyFn P D) e (A₀ + fieldOfCoord x) B‖ₑ ^ (2 : ℝ) ∂μ) ^
      (1 / 2 : ℝ) = eLpNorm (fun x => fBracket Γ J (M2.PolyBridge.polyFn P D) e (A₀ + fieldOfCoord x) B) 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    simp
  rw [heq]
  have hp : ∀ α, Continuous fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      M2.polyEvalT (MFam.bracket Γ J P e α) D (Sum.elim (A₀ + fieldOfCoord x) B) := fun α =>
    continuous_polyEvalT _ _ fun k => by
      rcases k with e' | f
      · exact (continuous_const.add (continuous_apply e' |>.comp YMFlow.Lib.Gaussian.continuous_fieldOfCoord))
      · exact continuous_const
  have h1 : eLpNorm (fun x => fBracket Γ J (M2.PolyBridge.polyFn P D) e (A₀ + fieldOfCoord x) B) 2 μ ≤
      eLpNorm (∑ α : LieIdx N, fun x => ‖M2.polyEvalT (MFam.bracket Γ J P e α) D (Sum.elim (A₀ + fieldOfCoord x) B)‖)
        2 μ :=
    eLpNorm_mono_real fun x => by
      refine (norm_fBracket_poly_le hΓ hsym J hP e _ B).trans (le_of_eq ?_)
      simp [Finset.sum_apply, Real.norm_eq_abs]
  refine h1.trans ((eLpNorm_sum_le (fun α _ => (hp α).norm.aestronglyMeasurable) (by norm_num)).trans ?_)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun α _ => by
    have := gam_nonneg D
    have : 0 ≤ 1 + ρ + σ * gam D := by positivity
    positivity]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [eLpNorm_norm]
  exact eLpNorm_polyEvalT_le e₀ _ D hS hσ0 hσ hρ hA hB

/-- The `L²` norm of `∂_{e'}G` from the size of its coefficients. -/
theorem lintegral_coordGrad_sq_le {G : Field (Torus Lf) (Lie N) → ℝ} (hG : Differentiable ℝ G)
    (A₀ : Field (Torus Lf) (Lie N)) (e' : Link (Torus Lf))
    (μ : Measure (EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N))) {τ : ℝ}
    (hτ : (∫⁻ x, coordDerivMax (fun Xs => dirDeriv G (A₀ + fieldOfCoord x)
      (Fin.cons e' Fin.elim0 : Fin 1 → Link (Torus Lf)) Xs) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal τ) :
    (∫⁻ x, ‖coordGrad G (A₀ + fieldOfCoord x) e'‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
      (Fintype.card (LieIdx N) : ℝ≥0∞) * ENNReal.ofReal τ := by
  set k : ℝ≥0∞ := (Fintype.card (LieIdx N) : ℝ≥0∞)
  have h1 : ∫⁻ x, ‖coordGrad G (A₀ + fieldOfCoord x) e'‖ₑ ^ (2 : ℝ) ∂μ ≤
      k ^ (2 : ℝ) * ∫⁻ x, coordDerivMax (fun Xs => dirDeriv G (A₀ + fieldOfCoord x)
        (Fin.cons e' Fin.elim0 : Fin 1 → Link (Torus Lf)) Xs) ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_const_mul' _ _ (by simp [k])]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (enorm_coordGrad_le hG _ e') (by norm_num)
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  exact mul_le_mul' le_rfl hτ

/-- **The Gaussian expectation of `𝓜_G f`** for a polynomial `f` and a `C¹` function `G` of the fine field. -/
theorem enorm_gaussExpT_MG_le {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D) (e₀ : Link (Torus Lf))
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ)
    {A₀ : Field (Torus Lf) (Lie N)} {B : Field (Torus Lc) (Lie N)} {ρ : ℝ} (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A₀ e‖ ≤ ρ)
    (hB : ∀ f, ‖B f‖ ≤ ρ) {RΓ : ℝ} (hRΓ : ∀ e, ∑ e', |Γ e e'| ≤ RΓ) {τ : ℝ}
    {G : Field (Torus Lf) (Lie N) → ℝ} (hG : ContDiff ℝ 1 G)
    (hτ : ∀ e', (∫⁻ x, coordDerivMax (fun Xs => dirDeriv G (A₀ + fieldOfCoord x)
      (Fin.cons e' Fin.elim0 : Fin 1 → Link (Torus Lf)) Xs) ^ (2 : ℝ)
        ∂(multivariateGaussian 0 (covMatT (N := N) Γ))) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal τ) :
    ‖gaussExpT (N := N) Γ (fun Z => MG Γ J (fun A _ => G A) (M2.PolyBridge.polyFn P D) (A₀ + Z) B)‖ₑ ≤
      ENNReal.ofReal ((1 + ρ + σ * gam D) ^ D * ∑ e, ∑ α : LieIdx N, ∑ a ∈ Finset.range (D + 1),
        ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |MFam.bracket Γ J P e α a s|) *
      ((Fintype.card (LieIdx N) : ℝ≥0∞) * ENNReal.ofReal τ) * ENNReal.ofReal RΓ := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (covMatT (N := N) Γ)
  set k : ℝ≥0∞ := (Fintype.card (LieIdx N) : ℝ≥0∞)
  set T := 1 + ρ + σ * gam D
  have hT : 0 ≤ T := by have := gam_nonneg D; positivity
  set X : Link (Torus Lf) → ℝ := fun e => ∑ α : LieIdx N, ∑ a ∈ Finset.range (D + 1),
    ∑ s : Fin a → MSlot (Link (Torus Lf)) (Link (Torus Lc)) N, |MFam.bracket Γ J P e α a s|
  have hX : ∀ e, 0 ≤ X e := fun e => by positivity
  set f := M2.PolyBridge.polyFn P D
  set F2 : Link (Torus Lf) → ℝ≥0∞ := fun e =>
    (∫⁻ x, ‖fBracket Γ J f e (A₀ + fieldOfCoord x) B‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  have hF2 : ∀ e, F2 e ≤ ENNReal.ofReal (T ^ D * X e) := fun e =>
    lintegral_fBracket_sq_le hΓ hsym J hP e e₀ hΓ hσ0 hσ hρ hA hB
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hfm : ∀ e, Measurable fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      ‖fBracket Γ J f e (A₀ + fieldOfCoord x) B‖ₑ := fun e =>
    measurable_enorm.comp (continuous_fBracket_poly hΓ hsym J hP e A₀ B).measurable
  have hgm : ∀ e', Measurable fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      ‖coordGrad (fun A' => G A') (A₀ + fieldOfCoord x) e'‖ₑ := fun e' =>
    measurable_enorm.comp ((YMFlow.Lib.Misc.continuous_coordGrad hG e').comp
      (continuous_const.add YMFlow.Lib.Gaussian.continuous_fieldOfCoord)).measurable
  have hterm : ∀ e e', ∫⁻ x, ENNReal.ofReal |Γ e e'| * (‖fBracket Γ J f e (A₀ + fieldOfCoord x) B‖ₑ *
      ‖coordGrad (fun A' => G A') (A₀ + fieldOfCoord x) e'‖ₑ) ∂μ ≤
      ENNReal.ofReal |Γ e e'| * (F2 e * (k * ENNReal.ofReal τ)) := by
    intro e e'
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (hfm e).aemeasurable
      (hgm e').aemeasurable
    simp only [Pi.mul_apply] at hcs
    refine hcs.trans (mul_le_mul' le_rfl ?_)
    exact lintegral_coordGrad_sq_le hGd A₀ e' μ (hτ e')
  have hmeas : ∀ e e', Measurable fun x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N) =>
      ENNReal.ofReal |Γ e e'| * (‖fBracket Γ J f e (A₀ + fieldOfCoord x) B‖ₑ *
        ‖coordGrad (fun A' => G A') (A₀ + fieldOfCoord x) e'‖ₑ) := fun e e' =>
    measurable_const.mul ((hfm e).mul (hgm e'))
  calc ‖gaussExpT (N := N) Γ (fun Z => MG Γ J (fun A _ => G A) f (A₀ + Z) B)‖ₑ
      ≤ ∫⁻ x, ‖MG Γ J (fun A _ => G A) f (A₀ + fieldOfCoord x) B‖ₑ ∂μ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, ∑ e, ∑ e', ENNReal.ofReal |Γ e e'| * (‖fBracket Γ J f e (A₀ + fieldOfCoord x) B‖ₑ *
          ‖coordGrad (fun A' => G A') (A₀ + fieldOfCoord x) e'‖ₑ) ∂μ :=
        lintegral_mono fun x => enorm_MG_le Γ J _ f _ B
    _ = ∑ e, ∑ e', ∫⁻ x, ENNReal.ofReal |Γ e e'| * (‖fBracket Γ J f e (A₀ + fieldOfCoord x) B‖ₑ *
          ‖coordGrad (fun A' => G A') (A₀ + fieldOfCoord x) e'‖ₑ) ∂μ := by
        rw [lintegral_finsetSum' _ fun e _ => (Finset.measurable_sum _ fun e' _ => hmeas e e').aemeasurable]
        exact Finset.sum_congr rfl fun e _ => lintegral_finsetSum' _ fun e' _ => (hmeas e e').aemeasurable
    _ ≤ ∑ e, ∑ e', ENNReal.ofReal |Γ e e'| * (F2 e * (k * ENNReal.ofReal τ)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hterm e e'
    _ ≤ ∑ e, ENNReal.ofReal (T ^ D * X e) * (k * ENNReal.ofReal τ) * ENNReal.ofReal RΓ := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun e' _ => abs_nonneg _, mul_comm,
          mul_assoc]
        refine (mul_le_mul' (hF2 e) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hRΓ e)))).trans
          (le_of_eq (by ring))
    _ = ENNReal.ofReal (T ^ D * ∑ e, X e) * (k * ENNReal.ofReal τ) * ENNReal.ofReal RΓ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun e _ =>
          mul_nonneg (pow_nonneg hT D) (hX e), Finset.mul_sum]

end YMFlow.M2.Proofs.Polynomials

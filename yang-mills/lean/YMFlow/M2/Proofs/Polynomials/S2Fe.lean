module

public import YMFlow.M2.Proofs.Polynomials.S2Int

/-!
# Polynomials, helper (Step 2): the bound of `F_e(𝓜_𝓡 f)`

`f_{[e]} = ∫_0^1 (∂_e f)^ϑ dϑ` and `∂_{e'}f_{[e]} = ∫_0^1 ϑ E[D_{e'}∂_e f] dϑ` (x.gaussequation, given as the
hypothesis `hderiv`), so `F_e` is at most the largest expectation of `|∂_e𝓜_𝓡f|` and `|D_{e'}∂_e𝓜_𝓡f|` at the
argument of `f^ϑ` (`S2Int`). With the coefficient sums of the derivatives of the polynomial factors
(`sum_cs_dfine_le`):
`F_e ≤ M Σ_k |Γ(e₁,e₂)| (T_p Σ_a |∂_{e,a}br_k| T + T_p |br_k| D(e₂))`, `T` a bound of the `L²` norms of the sizes of the
first two derivatives of `𝓡`, `D(e₂)` one of those with the links `e₂, e` and `e₂, e, e'`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MvPolynomial MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

theorem enorm_intervalIntegral_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → E}
    {X : ℝ≥0∞} (hX : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ‖h ϑ‖ₑ ≤ X) : ‖∫ ϑ in (0 : ℝ)..1, h ϑ‖ₑ ≤ X := by
  by_cases hXt : X = ⊤
  · simp [hXt]
  have h1 : ∀ ϑ ∈ Set.uIoc (0 : ℝ) 1, ‖h ϑ‖ ≤ X.toReal := fun ϑ hϑ => by
    have hm : ϑ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hϑ
      exact Set.Ioc_subset_Icc_self hϑ
    have := hX ϑ hm
    rw [← ofReal_norm] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hXt).1 this
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖∫ ϑ in (0 : ℝ)..1, h ϑ‖ ≤ ENNReal.ofReal (X.toReal * |(1 : ℝ) - 0|) :=
        ENNReal.ofReal_le_ofReal h2
    _ = X := by simp [ENNReal.ofReal_toReal hXt]

theorem enorm_gaussExpV_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (g : Field (Torus Lf) (Lie N) → E) :
    ‖gaussExpV Γ g‖ₑ ≤ ∫⁻ x, ‖g (fieldOfCoord x)‖ₑ ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) :=
  enorm_integral_le_lintegral_enorm _

theorem enorm_smul_le_of_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1) (v : E) : ‖ϑ • v‖ₑ ≤ ‖v‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hϑ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hϑ.2

/-- The number `M` of the bound. -/
def feM (N d : ℕ) : ℕ := (Fintype.card (LieIdx N) + 1) ^ 2 * (d + 2)

section Comb

variable {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
  {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ} (hP : P.DegLE d) (τ : ℝ) (hτ : 0 ≤ τ)
  (e : Link (Torus Lf)) (T : ℝ≥0∞) (Dk : Link (Torus Lf) → ℝ≥0∞)

/-- The bound of `F_e`. -/
def feX (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (d : ℕ) (τ : ℝ) (e : Link (Torus Lf)) (T : ℝ≥0∞)
    (Dk : Link (Torus Lf) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ * (ENNReal.ofReal (τ * ∑ a, cs (Q1 Γ J P k e a) d) * T +
    ENNReal.ofReal (τ * cs (Q0 Γ J P k) d) * Dk k.2.1)

theorem ofReal_natCast_mul (x : ℝ) (n : ℕ) :
    ENNReal.ofReal ((n : ℝ) * x) = (n : ℝ≥0∞) * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem cs_Q1_le_sum (k : TIdx Lf N) (a : LieIdx N) : cs (Q1 Γ J P k e a) d ≤ ∑ a, cs (Q1 Γ J P k e a) d :=
  Finset.single_le_sum (f := fun a => cs (Q1 Γ J P k e a) d) (fun _ _ => cs_nonneg _ _) (Finset.mem_univ a)

include hP in
theorem cs_Q1_le (k : TIdx Lf N) (e' : Link (Torus Lf)) (c : LieIdx N) :
    cs (Q1 Γ J P k e' c) d ≤ ((d + 1 : ℕ) : ℝ) * cs (Q0 Γ J P k) d := by
  have h := sum_cs_dfine_le (Q0_degLE (Γ := Γ) (J := J) hP k)
  push_cast
  refine le_trans ?_ h
  refine (Finset.single_le_sum (f := fun α => cs (MFam.dfine (Q0 Γ J P k) e' α) d)
    (fun _ _ => cs_nonneg _ _) (Finset.mem_univ c)).trans ?_
  exact Finset.single_le_sum (f := fun x => ∑ α, cs (MFam.dfine (Q0 Γ J P k) x α) d)
    (fun _ _ => Finset.sum_nonneg fun _ _ => cs_nonneg _ _) (Finset.mem_univ e')

include hP in
theorem cs_Q2_le (k : TIdx Lf N) (a : LieIdx N) (e' : Link (Torus Lf)) (c : LieIdx N) :
    cs (Q2 Γ J P k e a e' c) d ≤ ((d + 1 : ℕ) : ℝ) * ∑ a, cs (Q1 Γ J P k e a) d := by
  have h := sum_cs_dfine_le (Q1_degLE (Γ := Γ) (J := J) hP k e a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cs_Q1_le_sum e k a) (by positivity))
  push_cast
  refine le_trans ?_ h
  refine (Finset.single_le_sum (f := fun α => cs (MFam.dfine (Q1 Γ J P k e a) e' α) d)
    (fun _ _ => cs_nonneg _ _) (Finset.mem_univ c)).trans ?_
  exact Finset.single_le_sum (f := fun x => ∑ α, cs (MFam.dfine (Q1 Γ J P k e a) x α) d)
    (fun _ _ => Finset.sum_nonneg fun _ _ => cs_nonneg _ _) (Finset.mem_univ e')

include hτ in
theorem I1_le :
    ∑ a, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (ENNReal.ofReal (τ * cs (Q1 Γ J P k e a) d) * T + ENNReal.ofReal (τ * cs (Q0 Γ J P k) d) * Dk k.2.1) ≤
      (feM N d : ℝ≥0∞) * feX Γ J P d τ e T Dk := by
  have h1 : ∀ a, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (ENNReal.ofReal (τ * cs (Q1 Γ J P k e a) d) * T + ENNReal.ofReal (τ * cs (Q0 Γ J P k) d) * Dk k.2.1) ≤
      feX Γ J P d τ e T Dk := fun a =>
    Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (cs_Q1_le_sum e k a) hτ)) le_rfl) le_rfl)
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  unfold feM
  exact_mod_cast (Nat.le_succ _).trans ((Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_right _
    (by omega)))

include hP hτ in
theorem I2_le (e' : Link (Torus Lf)) :
    ∑ a, ∑ c, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (ENNReal.ofReal (τ * cs (Q0 Γ J P k) d) * Dk k.2.1 +
          ENNReal.ofReal (τ * cs (Q1 Γ J P k e' c) d) * Dk k.2.1 +
          (ENNReal.ofReal (τ * cs (Q2 Γ J P k e a e' c) d) * T +
            ENNReal.ofReal (τ * cs (Q1 Γ J P k e a) d) * T)) ≤
      (feM N d : ℝ≥0∞) * feX Γ J P d τ e T Dk := by
  set n := Fintype.card (LieIdx N)
  have h1 : ∀ a c, ∑ k : TIdx Lf N, ‖gT Γ k‖ₑ *
        (ENNReal.ofReal (τ * cs (Q0 Γ J P k) d) * Dk k.2.1 +
          ENNReal.ofReal (τ * cs (Q1 Γ J P k e' c) d) * Dk k.2.1 +
          (ENNReal.ofReal (τ * cs (Q2 Γ J P k e a e' c) d) * T +
            ENNReal.ofReal (τ * cs (Q1 Γ J P k e a) d) * T)) ≤
      ((d + 2 : ℕ) : ℝ≥0∞) * feX Γ J P d τ e T Dk := fun a c => by
    rw [feX, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    set Y1 := ENNReal.ofReal (τ * cs (Q0 Γ J P k) d) * Dk k.2.1
    set Y2 := ENNReal.ofReal (τ * ∑ a, cs (Q1 Γ J P k e a) d) * T
    have e1 : ENNReal.ofReal (τ * cs (Q1 Γ J P k e' c) d) * Dk k.2.1 ≤ ((d + 1 : ℕ) : ℝ≥0∞) * Y1 := by
      rw [← mul_assoc, ← ofReal_natCast_mul]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      nlinarith [cs_Q1_le (Γ := Γ) (J := J) hP k e' c, cs_nonneg (Q0 Γ J P k) d]
    have e2 : ENNReal.ofReal (τ * cs (Q2 Γ J P k e a e' c) d) * T ≤ ((d + 1 : ℕ) : ℝ≥0∞) * Y2 := by
      rw [← mul_assoc, ← ofReal_natCast_mul]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      nlinarith [cs_Q2_le (Γ := Γ) (J := J) hP e k a e' c, Finset.sum_nonneg (s := Finset.univ) fun a _ => cs_nonneg (Q1 Γ J P k e a) d]
    have e3 : ENNReal.ofReal (τ * cs (Q1 Γ J P k e a) d) * T ≤ Y2 :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cs_Q1_le_sum e k a) hτ)) le_rfl
    calc ‖gT Γ k‖ₑ * (Y1 + ENNReal.ofReal (τ * cs (Q1 Γ J P k e' c) d) * Dk k.2.1 +
          (ENNReal.ofReal (τ * cs (Q2 Γ J P k e a e' c) d) * T + ENNReal.ofReal (τ * cs (Q1 Γ J P k e a) d) * T))
        ≤ ‖gT Γ k‖ₑ * (Y1 + ((d + 1 : ℕ) : ℝ≥0∞) * Y1 + (((d + 1 : ℕ) : ℝ≥0∞) * Y2 + Y2)) :=
          mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl e1) (add_le_add e2 e3))
      _ = ((d + 2 : ℕ) : ℝ≥0∞) * (‖gT Γ k‖ₑ * (Y2 + Y1)) := by
          push_cast
          ring
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => h1 a c).trans ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  unfold feM
  have hn : Fintype.card (LieIdx N) * Fintype.card (LieIdx N) * (d + 2) ≤
      (Fintype.card (LieIdx N) + 1) ^ 2 * (d + 2) := Nat.mul_le_mul_right _ (by nlinarith)
  exact_mod_cast hn

end Comb

/-- **The bound of `F_e(𝓜_𝓡 f)`.** -/
theorem feSup_MG_le {b : ℕ} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {d : ℕ} (hP : P.DegLE d)
    {R : Field (Torus Lf) (Lie N) → ℝ} (hR : ContDiff ℝ 3 R) {ρ ρ' σ : ℝ} (hρ' : 0 ≤ ρ') (hσ0 : 0 ≤ σ)
    (hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ) (e : Link (Torus Lf))
    (hsh : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) → (∀ e, ‖shiftT J ϑ A B e‖ ≤ ρ') ∧ ∀ f, ‖B f‖ ≤ ρ')
    (hderiv : ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)), (∀ e'', inTreeT b e'' → A e'' = 0) →
      ∀ e', ¬ inTreeT b e' →
        HasFDerivAt (fun X : Lie N =>
            fBracket Γ J (MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d)) e (A + atLink e' X) B)
          (∫ ϑ in (0 : ℝ)..1, ϑ • gaussExpV Γ (fun Z => fderiv ℝ (fun X : Lie N =>
            coordGrad (fun A' => MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) A' B)
              (thetaArg J ϑ A B Z + atLink e' X) e) 0)) 0)
    {T : ℝ≥0∞} {Dk : Link (Torus Lf) → ℝ≥0∞}
    (hT : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) →
        (∀ e₂, L2c Γ J ϑ A B R ![e₂] ≤ T) ∧ ∀ e₂ e₃, L2c Γ J ϑ A B R ![e₂, e₃] ≤ T)
    (hDk : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)),
      (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) →
        (∀ e₂, L2c Γ J ϑ A B R ![e₂, e] ≤ Dk e₂) ∧ ∀ e₂ e', L2c Γ J ϑ A B R ![e₂, e, e'] ≤ Dk e₂) :
    FeSup b Γ J (MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d)) ρ e ≤
      (feM N d : ℝ≥0∞) * feX Γ J P d (Tp ρ' σ d) e T Dk := by
  have hτ := Tp_nonneg hρ' hσ0 d
  have hRd : Differentiable ℝ R := hR.differentiable (by norm_num)
  have hR2 : ContDiff ℝ 2 R := hR.of_le (by norm_num)
  unfold FeSup
  refine iSup_le fun e' => iSup_le fun he' => iSup_le fun A => iSup_le fun hA0 => iSup_le fun B =>
    iSup_le fun hA => iSup_le fun hB => ?_
  have hG : (fun Y => MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) Y B) = Gsum Γ J P d B R :=
    MG_R_eq hΓ hsym J hP hRd B
  refine max_le ?_ ?_
  · change ‖fBracket Γ J (MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d)) e A B‖ₑ ≤ _
    unfold fBracket
    refine enorm_intervalIntegral_le fun ϑ hϑ => ?_
    obtain ⟨hsA, hsB⟩ := hsh ϑ hϑ A B hA hB
    unfold gradTheta
    refine (enorm_gaussExpV_le Γ _).trans ?_
    rw [hG]
    refine (lintegral_coordGrad_le hΓ J hP hϑ hσ0 hσ hρ' hsA hsB hR2 e (hT ϑ hϑ A B hA hB).1
      (hDk ϑ hϑ A B hA hB).1).trans ?_
    exact I1_le _ hτ e T Dk
  · change ‖fderiv ℝ (fun X : Lie N => fBracket Γ J (MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d)) e
      (A + atLink e' X) B) 0‖ₑ ≤ _
    rw [(hderiv A B hA0 e' he').fderiv]
    refine enorm_intervalIntegral_le fun ϑ hϑ => ?_
    obtain ⟨hsA, hsB⟩ := hsh ϑ hϑ A B hA hB
    refine (enorm_smul_le_of_mem (E := Lie N →L[ℝ] Lie N) hϑ _).trans ?_
    refine (enorm_gaussExpV_le Γ _).trans ?_
    rw [hG]
    refine (lintegral_fderiv_coordGrad_le hΓ J hP hϑ hσ0 hσ hρ' hsA hsB hR e e' (hT ϑ hϑ A B hA hB).1
      (hT ϑ hϑ A B hA hB).2 (hDk ϑ hϑ A B hA hB).1 fun e₂ => (hDk ϑ hϑ A B hA hB).2 e₂ e').trans ?_
    exact I2_le hP _ hτ e T Dk e'

end YMFlow.M2.Proofs.Polynomials

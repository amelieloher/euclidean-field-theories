module

public import YMFlow.M2.Proofs.Polynomials.S2Ana
public import YMFlow.M2.Proofs.Polynomials.S2T
public import YMFlow.M2.Proofs.Polynomials.S2Interp
public import YMFlow.M2.Proofs.Polynomials.CovMain

/-!
# Polynomials, helper (Step 2): the two premises of l.hsequation for `G = 𝓜_𝓡 f` on the data

For a local polynomial `f = polyFn P d` (locality norm at most one) and `G = 𝓜_𝓡 f`, every `F_e(G)` is bounded by
`S2Fe` with:
* `T`: the sizes of the derivatives of `𝓡` at the shifted Gaussian field, by l.gaussaverage PartT (the shift
  `ϑA + (1-ϑ)JB` is at most `(1+R₁)2L^{2D+7} ≤ L^{D_T}`, the covariance `(1-ϑ²)Γ` has diagonal at most `D_T`);
* the decay of those with the links `e₂, e` (e.everyfield of `𝓡`);
and the sums are those of `prem_le`.
-/

@[expose] public section
noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow YMFlow.M2 MvPolynomial MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+}

/-- The sizes of the derivatives of `𝓡` from the sums of l.gaussaverage. -/
theorem L2c_of_partT {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc (0 : ℝ) 1)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {R : Field (Torus Lf) (Lie N) → ℝ}
    (hR : ContDiff ℝ 3 R) {DT : ℝ} (hDT : 0 ≤ DT) {τ : ℝ≥0∞}
    (h : ∀ j ∈ Finset.range 3, ∀ e₁ : Link (Torus Lf), ∑ es : Fin j → Link (Torus Lf),
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus Lf)) : ℝ)) ^ DT) *
        (∫⁻ x, coordDerivMax (fun Xs => dirDeriv R (shiftT J ϑ A B + fieldOfCoord x)
          (Fin.cons e₁ es : Fin (j + 1) → Link (Torus Lf)) Xs) ^ (2 : ℝ)
          ∂(multivariateGaussian 0 ((1 - ϑ ^ 2) • covMatT (N := N) Γ))) ^ ((1 : ℝ) / 2) ≤ τ) :
    (∀ e₂, L2c Γ J ϑ A B R ![e₂] ≤ τ) ∧ (∀ e₂ e₃, L2c Γ J ϑ A B R ![e₂, e₃] ≤ τ) ∧
      ∀ e₂ e₃ e₄, L2c Γ J ϑ A B R ![e₂, e₃, e₄] ≤ τ :=
  ⟨fun e₂ => L2c_le_of_sum hΓ J hϑ A B (j := 0) (hR.of_le (by norm_num)) hDT e₂ ![] (h 0 (by simp) e₂),
    fun e₂ e₃ => L2c_le_of_sum hΓ J hϑ A B (j := 1) (hR.of_le (by norm_num)) hDT e₂ ![e₃] (h 1 (by simp) e₂),
    fun e₂ e₃ e₄ => L2c_le_of_sum hΓ J hϑ A B (j := 2) (hR.of_le (by norm_num)) hDT e₂ ![e₃, e₄]
      (h 2 (by simp) e₂)⟩

section Flow

variable {ε : ℝ} {K : Construction N ε}

/-- The sizes of the derivatives of `𝓡` at the links `e₂, e(, e')` from (e.everyfield). -/
theorem L2c_decay (hR : M2.Remainder.Stmt N ε K) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ} {c C : ℝ} (hC : 0 ≤ C)
    (F : Flow K) (m : ℕ) (hm : F.Def m) (hβ0 : 0 ≤ F.βs m) (W : Fin (q + 1) → LocalAction N c' Cj')
    (hEF : EveryFieldFam c C (F.βs m) (F.remTerm m hm q W))
    (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ) {Lc : ℕ+}
    (J : Link (Torus (F.side m)) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (e₂ e : Link (Torus (F.side m))) :
    L2c Γ J ϑ A B (remainderR F m hm W) ![e₂, e] ≤ ENNReal.ofReal (C * F.βs m ^ C *
      Real.exp (-(c / (1 + Real.log (F.βs m) ^ 2) * (pdist e₂.1 e.1 : ℝ)))) ∧
    ∀ e', L2c Γ J ϑ A B (remainderR F m hm W) ![e₂, e, e'] ≤ ENNReal.ofReal (C * F.βs m ^ C *
      Real.exp (-(c / (1 + Real.log (F.βs m) ^ 2) * (pdist e₂.1 e.1 : ℝ)))) := by
  have hmax : ∀ x : ℕ, x = pdist e₂.1 e.1 →
      max (C * F.βs m ^ C * Real.exp (-(c * (x : ℝ)) / (1 + Real.log (F.βs m) ^ 2))) 0 ≤
        C * F.βs m ^ C * Real.exp (-(c / (1 + Real.log (F.βs m) ^ 2) * (pdist e₂.1 e.1 : ℝ))) := by
    intro x hx
    have hβ : 0 ≤ F.βs m ^ C := Real.rpow_nonneg hβ0 _
    have e1 : -(c * (x : ℝ)) / (1 + Real.log (F.βs m) ^ 2) =
        -(c / (1 + Real.log (F.βs m) ^ 2) * (pdist e₂.1 e.1 : ℝ)) := by rw [hx]; ring
    rw [e1]
    exact max_le le_rfl (mul_nonneg (mul_nonneg hC hβ) (Real.exp_pos _).le)
  refine ⟨L2c_le_of_pointwise _ _ _ _ _ _ _ fun Y => ?_, fun e' => L2c_le_of_pointwise _ _ _ _ _ _ _ fun Y => ?_⟩
  · exact (cdm_le_decay hR F m hm W hEF (j' := 1) (by norm_num) ![e₂, e] 0 Y).trans
      (ENNReal.ofReal_le_ofReal (hmax _ rfl))
  · exact (cdm_le_decay hR F m hm W hEF (j' := 2) (by norm_num) ![e₂, e, e'] 0 Y).trans
      (ENNReal.ofReal_le_ofReal (hmax _ rfl))

/-- **The two premises of l.hsequation for `G = 𝓜_𝓡 f`** (`w = u`), `f` local with locality norm at most one. -/
theorem prem_G (hGE : M2.GaussEquation.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K)
    (hR : M2.Remainder.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q : ℕ) {u : ℝ} (hu : 0 ≤ u) (CW : ℝ) (CR : ℝ → ℝ → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (d : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ (Cf Cfar : ℝ → ℝ) (A₁ : ℝ), ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    M2.OneStepDataWith K q W u CW CR →
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (Yset : Finset (Pt (Torus (F.side m))))
      (o' : Pt (Torus (F.side m))), A₁ ≤ F.βs m → Yset.Nonempty →
      (∀ y ∈ Yset, (pdist y o' : ℝ) ≤ K.b * Real.log (F.βs m) ^ 4) →
      ∀ P : MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N, P.DegLE d →
      polyLocNorm (posAllT K.b (F.side (m + 1)) (F.side m)) Yset ν P ≤ ENNReal.ofReal 1 →
      (∀ ε' : ℝ, 0 < ε' → ∑ e : FreeT K.b (F.side m),
        FeSup K.b (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
            (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d))
          (2 * Real.log (F.βs m) ^ (2 * D + 7)) e.1 ≤ ENNReal.ofReal (Cf ε' * F.βs m ^ (-u + ε'))) ∧
      (∀ v : ℝ, ∑ e ∈ Finset.univ.filter (fun e : FreeT K.b (F.side m) =>
          Real.log (F.βs m) ^ 5 < (pdist e.1.1 o' : ℝ)),
        FeSup K.b (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
          (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
          (MG (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
            (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
            (fun A' _ => remainderR F m hm1.prev (W F m hm1.prev) A') (M2.PolyBridge.polyFn P d))
          (2 * Real.log (F.βs m) ^ (2 * D + 7)) e.1 ≤ ENNReal.ofReal (Cfar v * F.βs m ^ (-v))) := by
  obtain ⟨c₀, CΓ, hc₀, hCΓ, hdec⟩ := exists_decay classFact hFl hc Cj CW
  have hCΓ0 : 0 ≤ CΓ := by linarith
  obtain ⟨R1, hR1, hR1S⟩ : ∃ R1 : ℝ, 1 ≤ R1 ∧ CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum c₀) ≤ R1 :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hdim0 : (0 : ℝ) ≤ (Fintype.card (LieIdx N) : ℝ) := Nat.cast_nonneg _
  obtain ⟨DT, hDT1, hDTD, hDTc⟩ : ∃ DT : ℝ, 1 ≤ DT ∧ 2 * D + 8 ≤ DT ∧
      (Fintype.card (LieIdx N) : ℝ) * CΓ ≤ DT :=
    ⟨max (2 * D + 8) ((Fintype.card (LieIdx N) : ℝ) * CΓ),
      (by linarith : (1 : ℝ) ≤ 2 * D + 8).trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨cE, CE, hcE, hCE, hEF⟩ := hR.2.2.2.2.2.2.1 q c Cj
  have hPT := fun (ε₁ : ℝ) (h : 0 < ε₁) => hGA.2.1 c Cj q u CW CR DT hDT1 ε₁ h
  set CT : ℝ → ℝ := fun ε₁ => if h : 0 < ε₁ then max (Classical.choose (hPT ε₁ h)) 0 else 0 with hCT_def
  have hCT0 : ∀ x, 0 ≤ CT x := fun x => by
    simp only [hCT_def]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  set r := min ν (c₀ / 2) with hr_def
  have hr : 0 < r := lt_min hν (half_pos hc₀)
  have hpt2 : 0 ≤ 4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (YMFlow.Lib.LatticeSym.sum_link_le (1 : ℕ+) (half_pos hc₀) (0 : Pt (Torus (1 : ℕ+))))
  have hH := YMFlow.Lib.Poly.heatC_nonneg hCΓ0 d
  have hX1 : 0 ≤ 1 + CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2)) := by
    have := mul_nonneg hCΓ0 hpt2; linarith
  set Kb : ℝ := (d + 1) * ((1 + CΓ * (4 * YMFlow.Lib.LatticeSym.ptSum (c₀ / 2))) ^ d *
    (YMFlow.Lib.Poly.heatC CΓ d * ((d + 1) * 1))) with hKb_def
  have hKb0 : 0 ≤ Kb := mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hX1 _) (mul_nonneg hH (by positivity)))
  set σ := Real.sqrt CΓ with hσ_def
  have hg := gam_nonneg d
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  set k0 : ℕ := Nat.ceil (2 * D + 7) with hk0_def
  set cτ : ℝ := (3 + 2 * R1 + σ * gam d) ^ d with hcτ_def
  have hcτ : 0 ≤ cτ := pow_nonneg (by have := mul_nonneg hσ0 hg; linarith) _
  obtain ⟨Cf, Cfar, A₁, hpre⟩ := prem_le (N := N) K.b d hr hKb0 (by linarith : (0 : ℝ) ≤ R1) hc₀ hCΓ0 hcτ
    (k0 * d) CT hCT0 hu hCE.le hcE
  refine ⟨Cf, Cfar, max A₁ (Real.exp (2 * (1 + R1))), ?_⟩
  intro W hW F m hm1 Yset o' hβ hY hYo P hP hPn
  set Γ := torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m) with hΓ_def
  set J := jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel with hJ_def
  set R := remainderR F m hm1.prev (W F m hm1.prev) with hR_def
  set Lg := Real.log (F.βs m) with hLg
  set ρ := 2 * Lg ^ (2 * D + 7) with hρ_def
  set ρ' := (1 + R1) * ρ with hρ'_def
  have hW0 := hW.2.2.1 F m hm1.prev
  have hS := covPSDT_data hGE hW F m hm1
  have hsym := gamma_symm_data hGE (W F m hm1.prev 0) hW0 F m hm1
  obtain ⟨hdΓ, hdJ⟩ := hdec (W F m hm1.prev 0) hW0 F m hm1
  have hrowΓ : ∀ e, ∑ e', |Γ e e'| ≤ R1 := fun e => (sum_abs_le_of_decay hc₀ hCΓ0 hdΓ e).trans hR1S
  have hrowJ : ∀ e, ∑ f, |J e f| ≤ R1 := fun e =>
    (sum_abs_J_le_of_decay (F.side_succ hm1) hc₀ hCΓ0 hdJ e).trans hR1S
  have habsΓ := abs_le_of_decay hc₀ hdΓ
  have hβe : Real.exp (2 * (1 + R1)) ≤ F.βs m := (le_max_right _ _).trans hβ
  have hβ0 : 0 < F.βs m := (Real.exp_pos _).trans_le hβe
  have hLR : 2 * (1 + R1) ≤ Lg := (Real.le_log_iff_exp_le hβ0).2 hβe
  have hL1 : 1 ≤ Lg := by linarith
  have hL0 : 0 ≤ Lg := by linarith
  have hLp : 0 ≤ Lg ^ (2 * D + 7) := Real.rpow_nonneg hL0 _
  have hρ0 : 0 ≤ ρ := mul_nonneg (by norm_num) hLp
  have hρ'0 : 0 ≤ ρ' := mul_nonneg (by linarith) hρ0
  have hρ'L : ρ' ≤ Lg ^ DT := by
    calc ρ' = 2 * (1 + R1) * Lg ^ (2 * D + 7) := by rw [hρ'_def, hρ_def]; ring
      _ ≤ Lg * Lg ^ (2 * D + 7) := mul_le_mul_of_nonneg_right hLR hLp
      _ = Lg ^ (2 * D + 8) := by rw [show 2 * D + 8 = (2 * D + 7) + 1 by ring, Real.rpow_add_one (by linarith)]; ring
      _ ≤ Lg ^ DT := Real.rpow_le_rpow_of_exponent_le hL1 hDTD
  have hσ : ∀ i, Real.sqrt (covMatT (N := N) Γ i i) ≤ σ := fun i => Real.sqrt_le_sqrt (by
    simp only [covMatT, if_true]; exact (le_abs_self _).trans (habsΓ _ _))
  have hsh : ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)), (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) →
      (∀ e, ‖shiftT J ϑ A B e‖ ≤ ρ') ∧ ∀ f, ‖B f‖ ≤ ρ' := by
    intro ϑ hϑ A B hA hB
    refine ⟨fun e => ?_, fun f => (hB f).trans (le_mul_of_one_le_left hρ0 (by linarith))⟩
    have hJB := YMFlow.Lib.Poly.norm_applyJT_le J B hρ0 hB e (hrowJ e)
    simp only [shiftT, Pi.add_apply, Pi.smul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hϑ.1,
      abs_of_nonneg (by linarith [hϑ.2])]
    have h1 : ϑ * ‖A e‖ ≤ 1 * ρ := mul_le_mul hϑ.2 (hA e) (norm_nonneg _) zero_le_one
    have h2 : (1 - ϑ) * ‖applyJT J B e‖ ≤ 1 * (R1 * ρ) :=
      mul_le_mul (by linarith [hϑ.1]) hJB (norm_nonneg _) zero_le_one
    rw [hρ'_def]
    linarith
  have hRc : ContDiff ℝ 6 R :=
    YMFlow.Lib.Taylor.contDiff_of_smoothSlices (hR.2.2.2.2.2.2.2 q c Cj F m hm1.prev (W F m hm1.prev) 0).1
  have hR3 : ContDiff ℝ 3 R := hRc.of_le (by norm_num)
  have hPTs : ∀ ε₁ (hε : 0 < ε₁), ∀ ϑ ∈ Set.Icc (0 : ℝ) 1, ∀ (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)), (∀ e, ‖A e‖ ≤ ρ) → (∀ f, ‖B f‖ ≤ ρ) →
      (∀ e₂, L2c Γ J ϑ A B R ![e₂] ≤ ENNReal.ofReal (CT ε₁ * F.βs m ^ (-u + ε₁))) ∧
      (∀ e₂ e₃, L2c Γ J ϑ A B R ![e₂, e₃] ≤ ENNReal.ofReal (CT ε₁ * F.βs m ^ (-u + ε₁))) ∧
      ∀ e₂ e₃ e₄, L2c Γ J ϑ A B R ![e₂, e₃, e₄] ≤ ENNReal.ofReal (CT ε₁ * F.βs m ^ (-u + ε₁)) := by
    intro ε₁ hε ϑ hϑ A B hA hB
    have hshA : ∀ e, ‖shiftT J ϑ A B e‖ ≤ Lg ^ DT := fun e => ((hsh ϑ hϑ A B hA hB).1 e).trans hρ'L
    have hpsd := posSemidef_scale hS hϑ
    have hdiag : ∀ e, ∑ a, ((1 - ϑ ^ 2) • covMatT (N := N) Γ) (e, a) (e, a) ≤ DT := fun e => by
      refine (Finset.sum_le_sum fun a _ =>
        diag_scale_le (fun i => Matrix.PosSemidef.diag_nonneg hS) hϑ (e, a)).trans ?_
      simp only [covMatT, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (habsΓ e e)) hdim0).trans hDTc
    have hspec := Classical.choose_spec (hPT ε₁ hε)
    have h := (hspec W hW F m hm1.prev (shiftT J ϑ A B) hshA _ hpsd hdiag).2.2
    refine L2c_of_partT hS J hϑ A B hR3 (by linarith) fun j hj e₁ =>
      (h j hj e₁).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [hCT_def, dif_pos hε]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ0.le _)
  obtain ⟨M6, hM6, hb6⟩ := exists_norm_iteratedFDeriv_remainderR_le6 hR F m hm1.prev (W F m hm1.prev)
  set G := MG Γ J (fun A' _ => R A') (M2.PolyBridge.polyFn P d) with hG_def
  have hGm : Measurable (fun x : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      G x.1 x.2) := (continuous_MG_R hS hsym J hP (hRc.of_le (by norm_num))).measurable
  have hGI : InterpHyp F m G := interpHyp_MG F m hS hsym J hP hR3 hM6 fun x j hj => hb6 x j (by omega)
  have hPI := hGE.2.1 c Cj (W F m hm1.prev 0) CW hW0 F m hm1 G hGm hGI
  set FS : Link (Torus (F.side m)) → ℝ≥0∞ := fun e =>
    if inTreeT K.b e then 0 else FeSup K.b Γ J G ρ e with hFS
  set τp := Tp ρ' σ d with hτp_def
  have hτp0 : 0 ≤ τp := Tp_nonneg hρ'0 hσ0 d
  have hτp : τp ≤ cτ * Lg ^ (k0 * d) := by
    have hk : Lg ^ (2 * D + 7) ≤ Lg ^ k0 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
    have hk1 : 1 ≤ Lg ^ k0 := one_le_pow₀ hL1
    have hbase : 1 + ρ' + σ * gam d ≤ (3 + 2 * R1 + σ * gam d) * Lg ^ k0 := by
      have hsg : 0 ≤ σ * gam d := mul_nonneg hσ0 hg
      have e1 : ρ' = 2 * (1 + R1) * Lg ^ (2 * D + 7) := by rw [hρ'_def, hρ_def]; ring
      have h3 : 2 * (1 + R1) * Lg ^ (2 * D + 7) ≤ 2 * (1 + R1) * Lg ^ k0 :=
        mul_le_mul_of_nonneg_left hk (by linarith)
      have h4 : σ * gam d ≤ σ * gam d * Lg ^ k0 := le_mul_of_one_le_right hsg hk1
      rw [e1]
      nlinarith
    calc τp = (1 + ρ' + σ * gam d) ^ d := rfl
      _ ≤ ((3 + 2 * R1 + σ * gam d) * Lg ^ k0) ^ d :=
          pow_le_pow_left₀ (by have := mul_nonneg hσ0 hg; linarith) hbase d
      _ = cτ * Lg ^ (k0 * d) := by rw [mul_pow, ← pow_mul]
  have hn : ∀ ε₁ : ℝ, 0 < ε₁ → ∀ e, FS e ≤ (feM N d : ℝ≥0∞) * feX Γ J P d τp e
      (ENNReal.ofReal (CT ε₁ * F.βs m ^ (-u + ε₁))) (fun _ => ENNReal.ofReal (CT ε₁ * F.βs m ^ (-u + ε₁))) := by
    intro ε₁ hε e
    simp only [hFS]
    split_ifs with he
    · exact zero_le
    · exact feSup_MG_le hS hsym J hP hR3 hρ'0 hσ0 hσ e hsh
        (fun A B hA e' he' => (hPI.2 A B hA).2.2.2.2.2.1 ⟨e, he⟩ ⟨e', he'⟩)
        (fun ϑ hϑ A B hA hB => ⟨(hPTs ε₁ hε ϑ hϑ A B hA hB).1, (hPTs ε₁ hε ϑ hϑ A B hA hB).2.1⟩)
        (fun ϑ hϑ A B hA hB => ⟨fun e₂ => (hPTs ε₁ hε ϑ hϑ A B hA hB).2.1 e₂ e,
          fun e₂ e' => (hPTs ε₁ hε ϑ hϑ A B hA hB).2.2 e₂ e e'⟩)
  have hLd := fun ϑ A B e₂ e => L2c_decay hR hCE.le F m hm1.prev hβ0.le (W F m hm1.prev)
    (hEF F m hm1.prev (W F m hm1.prev)) Γ J ϑ A B e₂ e
  have hf : ∀ ε₁ : ℝ, 0 < ε₁ → ∀ e, FS e ≤ (feM N d : ℝ≥0∞) * feX Γ J P d τp e
      (ENNReal.ofReal (CT ε₁ * F.βs m ^ (-u + ε₁)))
      (fun e₂ => ENNReal.ofReal (CE * F.βs m ^ CE * Real.exp (-(cE / (1 + Lg ^ 2) * (pdist e₂.1 e.1 : ℝ))))) := by
    intro ε₁ hε e
    simp only [hFS]
    split_ifs with he
    · exact zero_le
    · exact feSup_MG_le hS hsym J hP hR3 hρ'0 hσ0 hσ e hsh
        (fun A B hA e' he' => (hPI.2 A B hA).2.2.2.2.2.1 ⟨e, he⟩ ⟨e', he'⟩)
        (fun ϑ hϑ A B hA hB => ⟨(hPTs ε₁ hε ϑ hϑ A B hA hB).1, (hPTs ε₁ hε ϑ hϑ A B hA hB).2.1⟩)
        (fun ϑ _ A B _ _ => ⟨fun e₂ => (hLd ϑ A B e₂ e).1, fun e₂ e' => (hLd ϑ A B e₂ e).2 e'⟩)
  have htot : YMFlow.Lib.Poly.tot (posAllT K.b (F.side (m + 1)) (F.side m)) Yset r 0 P d ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
      ((ofReal_tot_le_polyLocNorm hr.le (min_le_left _ _) P d).trans hPn)
  have hKb : ∑ x : Link (Torus (F.side m)), ∑ α : LieIdx N,
      YMFlow.Lib.Poly.tot (posAllT K.b (F.side (m + 1)) (F.side m)) Yset r (posDistTo Yset x.1)
        (MFam.bracket Γ J P x α) d ≤ Kb := by
    refine (sum_tot_bracket_le (F.side_succ hm1) hc₀ hCΓ0 hr.le (min_le_right _ _) habsΓ hdJ hP).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htot (by positivity)) hH) (pow_nonneg hX1 _)) (by positivity)
  have hres := hpre (F.side (m + 1)) (F.side m) Γ J P Yset o' (F.βs m) τp FS hP hKb hrowΓ hdΓ hY hYo
    ((le_max_left _ _).trans hβ) hτp0 hτp hn hf
  have hFSe : ∀ e : FreeT K.b (F.side m), FS e.1 = FeSup K.b Γ J G ρ e.1 := fun e => if_neg e.2
  refine ⟨fun ε' hε' => ?_, fun v => ?_⟩
  · calc ∑ e : FreeT K.b (F.side m), FeSup K.b Γ J G ρ e.1 = ∑ e : FreeT K.b (F.side m), FS e.1 :=
          Finset.sum_congr rfl fun e _ => (hFSe e).symm
      _ ≤ _ := hres.1 ε' hε'
  · calc ∑ e ∈ Finset.univ.filter (fun e : FreeT K.b (F.side m) => Lg ^ 5 < (pdist e.1.1 o' : ℝ)),
          FeSup K.b Γ J G ρ e.1 =
        ∑ e ∈ Finset.univ.filter (fun e : FreeT K.b (F.side m) => Lg ^ 5 < (pdist e.1.1 o' : ℝ)), FS e.1 :=
          Finset.sum_congr rfl fun e _ => (hFSe e).symm
      _ ≤ _ := hres.2 v

end Flow

end YMFlow.M2.Proofs.Polynomials

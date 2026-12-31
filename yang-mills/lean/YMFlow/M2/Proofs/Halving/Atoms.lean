module

public import YMFlow.M2.Proofs.Halving.PairNum
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# x.halving: the quantities of one pair as functions of `L = log β_m`

With `ℓ = b^j ∈ [L^{100}, bL^{100}]`, `C^j ≤ max(C,1) L^{a_C}` and `L' ≤ c_B L`: the column sums, tails,
`|Y|`, `α`, `λ` are bounded by polynomials in `L` (the tails with the factor `e^{-cL⁴/2}`).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `max(C,1) L^{a_C}`. -/
@[expose] def GU (K : Construction N ε) (C L : ℝ) : ℝ := max C 1 * L ^ aCof K C

/-- `ℓ ≤ bL^{100}`. -/
@[expose] def ellU (K : Construction N ε) (L : ℝ) : ℝ := K.b * L ^ 100

/-- The bound of the column sums. -/
@[expose] def colU (K : Construction N ε) (c C L : ℝ) : ℝ :=
  GU K C L * (4 * ((1 + 8 / c) * ellU K L) ^ 4)

/-- The bound of the tails (without `e^{-cL⁴/2}`). -/
@[expose] def tailU (K : Construction N ε) (c C L : ℝ) : ℝ :=
  GU K C L * (4 * ((1 + 16 / c) * ellU K L) ^ 4)

/-- The bound of `|Y|`. -/
@[expose] def cardU (K : Construction N ε) (L : ℝ) : ℝ :=
  324 * ((1 + cB K ^ 4) * ellU K L * L ^ 4) ^ 4

theorem GU_nonneg (K : Construction N ε) (C : ℝ) {L : ℝ} (hL : 1 ≤ L) : 0 ≤ GU K C L := by
  unfold GU; have : 0 ≤ L ^ aCof K C := Real.rpow_nonneg (by linarith) _
  have : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  positivity

theorem isPoly_GU (K : Construction N ε) (C : ℝ) : IsPoly (GU K C) :=
  (IsPoly.mul (IsPoly.const (le_trans zero_le_one (le_max_right C 1))) (IsPoly.rpow _)).mono
    (fun _ hL => GU_nonneg K C hL) fun _ _ => le_rfl

theorem isPoly_ellU (K : Construction N ε) : IsPoly (ellU K) :=
  IsPoly.mul (IsPoly.const (Nat.cast_nonneg _)) (IsPoly.npow 100)

theorem IsPoly.pow4 {P : ℝ → ℝ} (hP : IsPoly P) : IsPoly fun L => P L ^ 4 :=
  (hP.mul (hP.mul (hP.mul hP))).mono (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)

theorem isPoly_colU (K : Construction N ε) {c : ℝ} (hc : 0 < c) (C : ℝ) : IsPoly (colU K c C) := by
  have hx : IsPoly fun L => (1 + 8 / c) * ellU K L :=
    IsPoly.mul (IsPoly.const (by positivity)) (isPoly_ellU K)
  exact IsPoly.mul (isPoly_GU K C) (IsPoly.mul (IsPoly.const (by norm_num)) hx.pow4)

theorem isPoly_tailU (K : Construction N ε) {c : ℝ} (hc : 0 < c) (C : ℝ) : IsPoly (tailU K c C) := by
  have hx : IsPoly fun L => (1 + 16 / c) * ellU K L :=
    IsPoly.mul (IsPoly.const (by positivity)) (isPoly_ellU K)
  exact IsPoly.mul (isPoly_GU K C) (IsPoly.mul (IsPoly.const (by norm_num)) hx.pow4)

theorem isPoly_cardU (K : Construction N ε) : IsPoly (cardU K) := by
  have h1 : IsPoly fun L => (1 + cB K ^ 4) * ellU K L * L ^ 4 :=
    (IsPoly.mul (IsPoly.mul (IsPoly.const (by positivity)) (isPoly_ellU K)) (IsPoly.npow 4))
  exact IsPoly.mul (IsPoly.const (by norm_num)) h1.pow4

/-! ## The bounds -/

theorem inv_pow_le_one (K : Construction N ε) (j : ℕ) : ((K.b : ℝ)⁻¹) ^ j ≤ 1 :=
  pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by have := K.three_le_b; exact_mod_cast (by omega : 1 ≤ K.b)))

theorem alpha_le {C : ℝ} (hC : 0 ≤ C) (j : ℕ) : alphaOf C K.b j ≤ C :=
  mul_le_of_le_one_right hC (inv_pow_le_one K j)

theorem lip_le {C : ℝ} (hC : 0 ≤ C) (j : ℕ) : lipOf C K.b j ≤ 4 * C := by
  unfold lipOf; have := mul_le_of_le_one_right hC (inv_pow_le_one K (2 * j)); linarith

variable {β : ℝ} {j : ℕ}

theorem gg_le_U (hβ : 3 ≤ β) (hj : IsHalvingDepth K.b β j) {C : ℝ} (hC : 0 < C) :
    ggOf C K.b j ≤ GU K C (Real.log β) + 2 * C := by
  unfold ggOf; have := pow_le_aC hβ hj hC; have := alpha_le (K := K) hC.le j; unfold GU; linarith

theorem colOf_le (hβ : 3 ≤ β) (hj : IsHalvingDepth K.b β j) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    colOf c C K.b j ≤ colU K c C (Real.log β) := by
  unfold colOf colU kapOf
  have hℓ1 := one_le_ell hβ hj
  have hℓ := ell_le hβ hj
  have e : 8 / (c / (K.b : ℝ) ^ j) = 8 / c * (K.b : ℝ) ^ j := by field_simp
  rw [e]
  have h8 : 0 < 8 / c := by positivity
  have h1 : 1 + 8 / c * (K.b : ℝ) ^ j ≤ (1 + 8 / c) * ellU K (Real.log β) := by
    unfold ellU; nlinarith
  have hG := pow_le_aC hβ hj hC
  gcongr
  · exact GU_nonneg K C (Lib.Gaussian.one_le_log hβ)
  · exact hG

theorem tailOf_le (hβ : 3 ≤ β) (hj : IsHalvingDepth K.b β j) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    tailOf c C K.b j ((K.b : ℝ) ^ j * Real.log β ^ 4) ≤
      tailU K c C (Real.log β) * Real.exp (-(c / 2 * Real.log β ^ 4)) := by
  unfold tailOf tailU kapOf
  have hℓ1 := one_le_ell hβ hj
  have hℓ := ell_le hβ hj
  have hℓ0 : (0 : ℝ) < (K.b : ℝ) ^ j := by linarith
  have e1 : c / (K.b : ℝ) ^ j / 2 * ((K.b : ℝ) ^ j * Real.log β ^ 4) = c / 2 * Real.log β ^ 4 := by
    field_simp
  have e2 : 8 / (c / (K.b : ℝ) ^ j / 2) = 16 / c * (K.b : ℝ) ^ j := by field_simp; ring
  rw [e1, e2]
  have h16 : 0 < 16 / c := by positivity
  have h1 : 1 + 16 / c * (K.b : ℝ) ^ j ≤ (1 + 16 / c) * ellU K (Real.log β) := by
    unfold ellU; nlinarith
  have hG := pow_le_aC hβ hj hC
  have hE : 0 ≤ Real.exp (-(c / 2 * Real.log β ^ 4)) := (Real.exp_pos _).le
  calc C ^ j * Real.exp (-(c / 2 * Real.log β ^ 4)) * (4 * (1 + 16 / c * (K.b : ℝ) ^ j) ^ 4)
      = C ^ j * (4 * (1 + 16 / c * (K.b : ℝ) ^ j) ^ 4) * Real.exp (-(c / 2 * Real.log β ^ 4)) := by
        ring
    _ ≤ GU K C (Real.log β) * (4 * ((1 + 16 / c) * ellU K (Real.log β)) ^ 4) *
          Real.exp (-(c / 2 * Real.log β ^ 4)) := by
        gcongr
        · exact GU_nonneg K C (Lib.Gaussian.one_le_log hβ)
        · exact hG

theorem card_le (hβ : 3 ≤ β) (hj : IsHalvingDepth K.b β j) {β' : ℝ} (hL' : 0 ≤ Real.log β')
    (hLL : Real.log β' ≤ cB K * Real.log β) (e : Link ℤ) :
    ((bigY β' K.b j e ((K.b : ℝ) ^ j * Real.log β ^ 4)).card : ℝ) ≤
        324 * ((K.b : ℝ) ^ j * Real.log β ^ 4 + Real.log β' ^ 4) ^ 4 ∧
      ((bigY β' K.b j e ((K.b : ℝ) ^ j * Real.log β ^ 4)).card : ℝ) ≤ cardU K (Real.log β) := by
  have hℓ1 := one_le_ell hβ hj
  have hℓ := ell_le hβ hj
  have hL := Lib.Gaussian.one_le_log hβ
  have hL4 : 1 ≤ Real.log β ^ 4 := one_le_pow₀ hL
  have hρ : 1 ≤ (K.b : ℝ) ^ j * Real.log β ^ 4 := by nlinarith
  have h1 := card_ballY (y := ctr K.b j e) (R := (K.b : ℝ) ^ j * Real.log β ^ 4 + Real.log β' ^ 4)
    (by have : 0 ≤ Real.log β' ^ 4 := by positivity
        linarith)
  refine ⟨h1, h1.trans ?_⟩
  unfold cardU
  have h4 : Real.log β' ^ 4 ≤ cB K ^ 4 * Real.log β ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL' hLL 4
  have h5 : (K.b : ℝ) ^ j * Real.log β ^ 4 + Real.log β' ^ 4 ≤
      (1 + cB K ^ 4) * ellU K (Real.log β) * Real.log β ^ 4 := by
    unfold ellU
    have hc4 : 0 ≤ cB K ^ 4 := by positivity
    have hX : 1 ≤ (K.b : ℝ) * Real.log β ^ 100 := hℓ1.trans hℓ
    have a1 : (K.b : ℝ) ^ j * Real.log β ^ 4 ≤ (K.b : ℝ) * Real.log β ^ 100 * Real.log β ^ 4 :=
      mul_le_mul_of_nonneg_right hℓ (by positivity)
    have a2 : cB K ^ 4 * Real.log β ^ 4 ≤ cB K ^ 4 * ((K.b : ℝ) * Real.log β ^ 100) * Real.log β ^ 4 := by
      have : 0 ≤ cB K ^ 4 * Real.log β ^ 4 := by positivity
      nlinarith
    have e : (1 + cB K ^ 4) * ((K.b : ℝ) * Real.log β ^ 100) * Real.log β ^ 4 =
        (K.b : ℝ) * Real.log β ^ 100 * Real.log β ^ 4 +
          cB K ^ 4 * ((K.b : ℝ) * Real.log β ^ 100) * Real.log β ^ 4 := by ring
    linarith
  gcongr

theorem coef_le (hβ : 3 ≤ β) (hj : IsHalvingDepth K.b β j) {β' C : ℝ} (hC : 0 < C)
    (hL' : 0 ≤ Real.log β') (hLL : Real.log β' ≤ cB K * Real.log β) (e : Link ℤ) :
    coefOf β' C K.b j e ((K.b : ℝ) ^ j * Real.log β ^ 4) ≤ Kc (cB K) C / Real.log β ^ 76 := by
  unfold coefOf alphaOf lipOf
  rw [pow_mul', inv_pow]
  exact coef_real (Lib.Gaussian.one_le_log hβ) (ell_ge hj) (one_le_ell hβ hj) hC (one_le_cB K) hL' hLL
    (card_le hβ hj hL' hLL e).1

/-! ## Powers of `β` and `β'` -/

theorem rp_kr {β β' Cb CB : ℝ} (hβ : 1 ≤ β) (h1 : β ≤ β') (h2 : β' ≤ Cb * β) (hCB : 0 ≤ CB)
    (hCb : 1 ≤ Cb) : CB * β' ^ CB ≤ CB * Cb ^ CB * β ^ CB := by
  have : β' ^ CB ≤ (Cb * β) ^ CB := Real.rpow_le_rpow (by linarith) h2 hCB
  rw [Real.mul_rpow (by linarith) (by linarith)] at this
  calc CB * β' ^ CB ≤ CB * (Cb ^ CB * β ^ CB) := mul_le_mul_of_nonneg_left this hCB
    _ = _ := by ring

theorem rp_neg {β β' w x0 : ℝ} (hβ : 1 ≤ β) (h1 : β ≤ β') (hw : w ≤ 0) (hwx : w ≤ x0) :
    β' ^ w ≤ β ^ x0 :=
  (Real.rpow_le_rpow_of_nonpos (by linarith) h1 hw).trans
    (Real.rpow_le_rpow_of_exponent_le hβ hwx)

theorem rp_kp {β β' Cb CB CG u x0 : ℝ} (hβ : 1 ≤ β) (h1 : β ≤ β') (h2 : β' ≤ Cb * β)
    (hCB : 0 ≤ CB) (hCb : 1 ≤ Cb) (hCG : 0 ≤ CG) (hux : -(u + 1) ≤ x0) :
    CB * β' ^ CB * (CG * β ^ (-(CB + u + 1))) ≤ CB * Cb ^ CB * CG * β ^ x0 := by
  have hk := rp_kr hβ h1 h2 hCB hCb
  have hβ0 : 0 < β := by linarith
  have e : β ^ CB * β ^ (-(CB + u + 1)) = β ^ (-(u + 1)) := by
    rw [← Real.rpow_add hβ0]; ring_nf
  have h3 : β ^ (-(u + 1)) ≤ β ^ x0 := Real.rpow_le_rpow_of_exponent_le hβ hux
  have h0 : 0 ≤ CG * β ^ (-(CB + u + 1)) := by positivity
  calc CB * β' ^ CB * (CG * β ^ (-(CB + u + 1))) ≤ CB * Cb ^ CB * β ^ CB * (CG * β ^ (-(CB + u + 1))) :=
        mul_le_mul_of_nonneg_right hk h0
    _ = CB * Cb ^ CB * CG * (β ^ CB * β ^ (-(CB + u + 1))) := by ring
    _ = CB * Cb ^ CB * CG * β ^ (-(u + 1)) := by rw [e]
    _ ≤ _ := by gcongr

end YMFlow.M2.Proofs.Halving

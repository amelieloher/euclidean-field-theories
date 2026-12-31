module

public import YMFlow.M2.Proofs.Halving.Atoms
public import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.Torus.Torus08

/-!
# x.halving: one pair, final form (case `j ≤ m`)

`|D³𝓡_m(B)(e₁,e₂,e₃)[u_a]| ≤ K_c L^{-76} ‖D³𝓡_{m'}‖_* + P₁(L) β^{x₀} + P₂(L) e^{-cL⁴/2} β^{C_B}` with
polynomials `P₁, P₂` in `L = log β_m` whose coefficients depend only on the constants.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} {D ε₁ : ℝ}

/-- `C_B Cβ^{C_B}`. -/
@[expose] def KBof (S : Setup K u cdec Cdec C2 C3 D ε₁) : ℝ := S.CB * Lib.Laplace.Cbeta K ^ S.CB

/-- The polynomial in front of `β^{x₀}`. -/
@[expose] def P1of (S : Setup K u cdec Cdec C2 C3 D ε₁) (L : ℝ) : ℝ :=
  colU K S.c S.C L * S.Cg + colU K S.c S.C L * GU K S.C L * S.C * S.CF +
    cardU K L * S.C * (2 * S.Cg + 16 * S.C ^ 2 * S.CF) +
    cardU K L * S.C * (16 * S.C ^ 2) * (cB K * L) ^ 8 * S.CR +
    colU K S.c S.C L * GU K S.C L * GU K S.C L * cardU K L * (KBof S * S.CG) + S.CT

/-- The polynomial in front of `e^{-cL⁴/2} β^{C_B}`. -/
@[expose] def P2of (S : Setup K u cdec Cdec C2 C3 D ε₁) (L : ℝ) : ℝ :=
  tailU K S.c S.C L * GU K S.C L * (GU K S.C L + 2 * S.C) * KBof S +
    tailU K S.c S.C L * GU K S.C L * S.C * KBof S

theorem KBof_nonneg (S : Setup K u cdec Cdec C2 C3 D ε₁) : 0 ≤ KBof S := by
  unfold KBof; have := S.one_le_CB; have := Lib.Laplace.one_le_Cbeta K
  have : 0 ≤ Lib.Laplace.Cbeta K ^ S.CB := Real.rpow_nonneg (by linarith) _
  positivity

theorem isPoly_P1 (S : Setup K u cdec Cdec C2 C3 D ε₁) : IsPoly (P1of S) := by
  have hc := S.c_pos; have hC := S.C_pos.le
  have hcol := isPoly_colU K hc S.C
  have hG := isPoly_GU K S.C
  have hcard := isPoly_cardU K
  have hK := KBof_nonneg S
  have h8 : IsPoly fun L => (cB K * L) ^ 8 :=
    (IsPoly.mul (IsPoly.const (k := cB K ^ 8) (pow_nonneg (by linarith [one_le_cB K]) 8))
      (IsPoly.npow 8)).mono
      (fun L hL => by have : 0 ≤ L := by linarith
                      have := one_le_cB K
                      positivity) fun L _ => le_of_eq (by ring)
  have := S.Cg_nonneg; have := S.CF_nonneg; have := S.CR_nonneg; have := S.CG_nonneg
  have := S.CT_nonneg
  exact ((((hcol.mul (IsPoly.const S.Cg_nonneg)).add
    (((hcol.mul hG).mul (IsPoly.const hC)).mul (IsPoly.const S.CF_nonneg))).add
    ((hcard.mul (IsPoly.const hC)).mul (IsPoly.const (by positivity)))).add
    ((((hcard.mul (IsPoly.const hC)).mul (IsPoly.const (by positivity))).mul h8).mul
      (IsPoly.const S.CR_nonneg))).add
    ((((hcol.mul hG).mul hG).mul hcard).mul (IsPoly.const (by positivity))) |>.add
    (IsPoly.const S.CT_nonneg)

theorem isPoly_P2 (S : Setup K u cdec Cdec C2 C3 D ε₁) : IsPoly (P2of S) := by
  have hc := S.c_pos; have hC := S.C_pos.le
  have ht := isPoly_tailU K hc S.C
  have hG := isPoly_GU K S.C
  have hK := KBof_nonneg S
  exact ((((ht.mul hG).mul (hG.add (IsPoly.const (by positivity)))).mul (IsPoly.const hK)).add
    (((ht.mul hG).mul (IsPoly.const hC)).mul (IsPoly.const hK)))

/-- **One pair, final form.** -/
theorem pair_final (S : Setup K u cdec Cdec C2 C3 D ε₁) (hu : 0 ≤ u)
    (Dt : ContractionData K u cdec Cdec C2 C3) {m : ℕ} (hm : m ≤ Dt.M) {j : ℕ}
    (hj : IsHalvingDepth K.b (Dt.βs m) j) (hjm : j ≤ m) (hL : 12 * max S.C 1 ≤ Real.log (Dt.βs m))
    (A : Field ℤ (Lie N)) (hA : ∀ f, ‖A f‖ ≤ Real.log (Dt.βs m) ^ D) (e₁ : Link ℤ)
    (q : Link ℤ × Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖(Dt.R m).deriv (cutField (Dt.βs m) A e₁) ![e₁, q.1, q.2] (Lib.Gaussian.bas as)‖ₑ ≤
      ENNReal.ofReal (Kc (cB K) S.C / Real.log (Dt.βs m) ^ 76) * starNorm (Dt.R (m - j)) D +
        ENNReal.ofReal (P1of S (Real.log (Dt.βs m)) * Dt.βs m ^ (-(u + 1 / 2) + Lib.Torus.rA ε₁) +
          P2of S (Real.log (Dt.βs m)) * Real.exp (-(S.c / 2 * Real.log (Dt.βs m) ^ 4)) *
            Dt.βs m ^ S.CB) := by
  have hβ := Dt.hyp.three_le m hm
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith
  have hL1 := Lib.Gaussian.one_le_log hβ
  obtain ⟨hb1, hb2, hLL⟩ := level_down Dt hm hj hjm
  have hL' : 0 ≤ Real.log (Dt.βs (m - j)) := Real.log_nonneg (by linarith)
  have hC := S.C_pos
  have hx0 : -(u + 1 / 2) + Lib.Torus.rA ε₁ ≤ 0 := by have := eh_le_half ε₁; linarith
  have hux : -(u + 1) ≤ -(u + 1 / 2) + Lib.Torus.rA ε₁ := by have := Lib.Torus.rA_pos S.eps_pos; linarith
  have hCB0 : 0 ≤ S.CB := by linarith [S.one_le_CB]
  have hβ0 : 0 < Dt.βs m := by linarith
  have hβ'0 : 0 < Dt.βs (m - j) := by linarith
  have h := pair_level S Dt hm hj hjm hL A hA e₁ q as
  have := S.CF_nonneg; have := S.Cg_nonneg; have := S.CR_nonneg; have := S.CG_nonneg
  have := S.CT_nonneg
  rw [conv_pair (starNorm (Dt.R (m - j)) D) hC.le (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)] at h
  refine h.trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (coef_le hβ hj hC hL' hLL q.1)) _) (ENNReal.ofReal_le_ofReal ?_))
  unfold restOf P1of P2of
  exact rest_real (by positivity) (by unfold ggOf alphaOf; positivity)
    (by unfold alphaOf; positivity) (by unfold lipOf; positivity) (by positivity) (by positivity)
    (by positivity) (Nat.cast_nonneg _) (by positivity) (by positivity) (by positivity)
    ((isPoly_colU K S.c_pos S.C).1 _ hL1) ((isPoly_tailU K S.c_pos S.C).1 _ hL1)
    ((isPoly_GU K S.C).1 _ hL1) ((isPoly_cardU K).1 _ hL1) (by have := one_le_cB K; positivity)
    hC.le (Real.exp_pos _).le
    (colOf_le hβ hj S.c_pos hC) (tailOf_le hβ hj S.c_pos hC) (pow_le_aC hβ hj hC)
    (gg_le_U hβ hj hC) (alpha_le hC.le j) (lip_le hC.le j)
    (rp_kr hβ1 hb1 hb2 hCB0 (Lib.Laplace.one_le_Cbeta K))
    (mul_le_mul_of_nonneg_left (rp_neg hβ1 hb1 (by linarith) hux) S.CF_nonneg)
    (mul_le_mul_of_nonneg_left (rp_neg hβ1 hb1 hx0 le_rfl) S.Cg_nonneg)
    (card_le hβ hj hL' hLL q.1).2
    (by rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) hLL 8) le_rfl
    (rp_kp hβ1 hb1 hb2 hCB0 (Lib.Laplace.one_le_Cbeta K) S.CG_nonneg hux) le_rfl

end YMFlow.M2.Proofs.Halving

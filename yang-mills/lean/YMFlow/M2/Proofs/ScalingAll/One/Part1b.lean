module

public import YMFlow.M2.Proofs.ScalingAll.One.Part1a
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03

/-!
# Part (i) of l.scaling: the coefficient and symbol bounds for one kernel `J`

From l.lift (`BodyOf`) and the fibre sums `W` of `𝓕`:
`|J^*F(fs)| ≤ A b^{-j} W` (degree `m+1 ≥ 3`) and `|Ĝ| ≤ C b^{-j(2(m+1)-4)} W ∏|v_s| ∏|X_s|`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

theorem body_le {p : BlockParams} {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL) {Km Kmj J : Kern} {j : ℕ}
    (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j) (e f : Link ℤ) :
    ENNReal.ofReal |J e f| ≤ ENNReal.ofReal (CL ^ j) := by
  refine ENNReal.ofReal_le_ofReal ((jm_decay hB e f).trans
    (mul_le_of_le_one_right (pow_nonneg hCL.le j) ?_))
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hcL.le (rho_nonneg _ _ _)))

theorem body_col_ne_top {p : BlockParams} (hb1 : 1 ≤ p.b) {cL CL : ℝ} (hcL : 0 < cL) {Km Kmj J : Kern}
    {j : ℕ} (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j) (f : Link ℤ) :
    ∑' e, ENNReal.ofReal |J e f| ≠ ⊤ := by
  have h := body_colB hb1 hcL hB f
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.1]
  exact ENNReal.ofReal_ne_top

theorem body_row_le {p : BlockParams} (hb1 : 1 ≤ p.b) {cL CL : ℝ} (hcL : 0 < cL) {Km Kmj J : Kern}
    {j : ℕ} (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j) (e : Link ℤ) :
    ∑' f, ENNReal.ofReal |J e f| ≤ ENNReal.ofReal (jRow cL CL j).toReal := by
  have h := body_rowB hb1 hcL hB e
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.1]
  exact ENNReal.ofReal_le_ofReal h.2

/-- The coefficient bound in ENNReal form. -/
theorem sup_bound_enn {p : BlockParams} (hb1 : 1 ≤ p.b) {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    {Km Kmj J : Kern} {j : ℕ} (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j) {m : ℕ}
    {F : Form N (m + 1)} {𝓕 : PForm N (m + 1)} (hF : PForm.Factorises F 𝓕) {Wr : ℝ}
    (hW : ∀ q, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = q}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal Wr)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (fs : Fin (m + 1) → Link ℤ) :
    (‖formPullK J F fs‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ m *
      ((4 * (ENNReal.ofReal ((2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ) *
        ((Fintype.card Lib.OneStep.PI : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (θ * cL)) *
          (4 * (((p.b ^ j : ℕ) : ℝ≥0∞) ^ 4 * Texp (θ * cL))))))) * ENNReal.ofReal Wr) := by
  have hsum := hsum_of 0 J 𝓕 (body_le hcL hCL hB) ENNReal.ofReal_ne_top
    (body_col_ne_top hb1 hcL hB) hW ENNReal.ofReal_ne_top fs
  have hc := coef_pull_le 0 hF fs hsum (M := ENNReal.ofReal (2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)))
    (fun q f => ENNReal.ofReal_le_ofReal (cj_sup hB q f)) hW
  have hcard : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by simp
  rw [hcard] at hc
  refine hc.trans ?_
  gcongr
  exact tsum_cj_le hb1 hcL hCL hB hθ0 hθ1 (fs 0)

/-- The constant of the coefficient bound. -/
@[expose] def supA (CL cL θ : ℝ) (m : ℕ) : ℝ :=
  (2 * CL) ^ m * (4 * ((2 * CL) ^ (1 - θ) * ((Fintype.card Lib.OneStep.PI : ℝ) *
    (Real.exp (θ * cL) * (4 * (Texp (θ * cL)).toReal)))))

theorem supA_nonneg {CL cL θ : ℝ} (hCL : 0 ≤ CL) (m : ℕ) : 0 ≤ supA CL cL θ m := by
  unfold supA; have := ENNReal.toReal_nonneg (a := Texp (θ * cL)); positivity

/-- **The coefficient bound**: `|J^*F(fs)| ≤ A b^{-j} W` in degree `m + 1 ≥ 3`. -/
theorem sup_bound {p : BlockParams} (hb : 3 ≤ p.b) {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    {Km Kmj J : Kern} {j : ℕ} (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j) {m : ℕ} (hm : 2 ≤ m)
    {F : Form N (m + 1)} {𝓕 : PForm N (m + 1)} (hF : PForm.Factorises F 𝓕) {Wr : ℝ} (hWr : 0 ≤ Wr)
    (hW : ∀ q, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = q}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal Wr)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4)
    (hθL : θ * Real.log (max 1 CL) ≤ 2 * Real.log p.b / 4) (fs : Fin (m + 1) → Link ℤ) :
    ‖formPullK J F fs‖ ≤ supA CL cL θ m * ((p.b : ℝ)⁻¹) ^ j * Wr := by
  have hb1 : 1 ≤ p.b := by omega
  have hbr : (1 : ℝ) < p.b := by exact_mod_cast (show 1 < p.b by omega)
  have h := sup_bound_enn hb1 hcL hCL hB hF hW hθ0 (by linarith) fs
  have hT := Texp_ne_top (a := θ * cL) (by positivity)
  have hne : ENNReal.ofReal (2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ m *
      ((4 * (ENNReal.ofReal ((2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ) *
        ((Fintype.card Lib.OneStep.PI : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (θ * cL)) *
          (4 * (((p.b ^ j : ℕ) : ℝ≥0∞) ^ 4 * Texp (θ * cL))))))) * ENNReal.ofReal Wr) ≠ ⊤ := by
    finiteness
  have h2 := ENNReal.toReal_mono hne h
  have hu : 0 ≤ ((p.b : ℝ)⁻¹) ^ (2 * j) := by positivity
  have ha : 0 ≤ 2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j) := by positivity
  have hr : 0 ≤ (2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ := by positivity
  simp only [coe_nnnorm, ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hWr,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h2
  refine h2.trans ?_
  push_cast
  have hk := key_pow_le hbr hCL.le hθ0 hθ hθL j m hm
  have hT0 := ENNReal.toReal_nonneg (a := Texp (θ * cL))
  calc (2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ m *
        (4 * ((2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ *
          ((Fintype.card Lib.OneStep.PI : ℝ) * (Real.exp (θ * cL) * (4 * (((p.b : ℝ) ^ j) ^ 4 *
            (Texp (θ * cL)).toReal))))) * Wr)
      = supA CL cL θ m * ((((p.b : ℝ)⁻¹) ^ (2 * j)) ^ m * (((p.b : ℝ) ^ j) ^ 4 *
          ((((p.b : ℝ)⁻¹) ^ (2 * j)) ^ (1 - θ) * (CL ^ j) ^ θ))) * Wr := by
        rw [mul_pow, Real.mul_rpow (by positivity) hu]
        unfold supA
        ring
    _ ≤ supA CL cL θ m * ((p.b : ℝ)⁻¹) ^ j * Wr := by
        gcongr
        exact supA_nonneg hCL.le m

theorem pow_symbol_eq {b : ℝ} (hb : b ≠ 0) (j m : ℕ) (hm : 1 ≤ m) :
    (b ^ j) ^ 4 * ((b⁻¹) ^ (2 * j)) ^ (m + 1) = (b⁻¹) ^ (j * (2 * (m + 1) - 4)) := by
  have e : 2 * j * (m + 1) = j * (2 * (m + 1) - 4) + j * 4 := by
    have : 4 ≤ 2 * (m + 1) := by omega
    rw [← mul_add, Nat.sub_add_cancel this]; ring
  calc (b ^ j) ^ 4 * ((b⁻¹) ^ (2 * j)) ^ (m + 1)
      = (b⁻¹) ^ (j * (2 * (m + 1) - 4)) * (b * b⁻¹) ^ (j * 4) := by
        rw [← pow_mul, ← pow_mul, e, pow_add, mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hb, one_pow, mul_one]

/-- The constant of the symbol bound. -/
@[expose] def symC (C : ℝ) (r m : ℕ) : ℝ := (Fintype.card Lib.OneStep.PI : ℝ) * 4 ^ (m + 1) * keyC C r ^ (m + 1)

theorem symC_nonneg {C : ℝ} (hC : 0 ≤ C) (r m : ℕ) : 0 ≤ symC C r m := by
  unfold symC; have := keyC_nonneg hC r; positivity

theorem card_cell (L : ℕ) :
    (Fintype.card ((Dir → Fin L) × Lib.OneStep.PI) : ℝ) = (Fintype.card Lib.OneStep.PI : ℝ) * (L : ℝ) ^ 4 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast; ring

theorem symbol_algebra {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : b ≠ 0) (j : ℕ) (cP K Wr : ℝ)
    (v : Fin (m + 1) → Dir → ℂ) (PX : ℝ) :
    cP * (b ^ j) ^ 4 * ((4 * ‖v 0‖ * (K * (b⁻¹) ^ (2 * j))) *
      (Wr * (PX * ∏ s : Fin m, (4 * ‖v s.succ‖ * (K * (b⁻¹) ^ (2 * j)))))) =
    cP * 4 ^ (m + 1) * K ^ (m + 1) * (b⁻¹) ^ (j * (2 * (m + 1) - 4)) * Wr * (∏ s, ‖v s‖) * PX := by
  rw [← pow_symbol_eq hb j m hm, Fin.prod_univ_succ (fun s => ‖v s‖), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **The symbol bound** for one kernel. -/
theorem symbol_bound {p : BlockParams} (hb : Odd p.b) {cL CL : ℝ} (hcL : 0 < cL) (hCL : 0 < CL)
    {Km Kmj J : Kern} {j : ℕ} (hB : M2.LiftAll.BodyOf p cL CL Km Kmj J j) {c ν C : ℝ}
    {G G' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB0 : M2.KmAll.Body c ν C Km G)
    (hBj : M2.KmAll.Body c ν C Kmj G') (hC : 0 ≤ C) (hAl : Symbols.Alias p.b p.r j) (hr : 2 ≤ p.r)
    (hJ : CovBy (p.b ^ j) J) {m : ℕ} (hm : 1 ≤ m) {F : Form N (m + 1)} {𝓕 : PForm N (m + 1)}
    (hF : PForm.Factorises F 𝓕) (h𝓕 : 𝓕.TransInv) {Wr : ℝ} (hWr : 0 ≤ Wr)
    (hW : ∀ q, ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = q}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal Wr)
    (ks : Fin m → Dir → ℝ) (v : Fin (m + 1) → Dir → ℂ) (Xs : Fin (m + 1) → Lie N) :
    ‖Form.symbol (formPullK J F) ks v Xs‖ ≤
      symC C p.r m * ((p.b : ℝ)⁻¹) ^ (j * (2 * (m + 1) - 4)) * Wr * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖ := by
  have hb1 : 1 ≤ p.b := hb.pos
  haveI : NeZero (p.b ^ j) := ⟨pow_ne_zero _ (by omega)⟩
  have hR := tsum_cj_row (body_row_le hb1 hcL hB)
  have hL := fun d : Dir => tsum_cj_le hb1 hcL hCL hB one_pos le_rfl ((0 : Pt ℤ), d)
  have hM : ∀ q f, ENNReal.ofReal |Cj J q f| ≤ ENNReal.ofReal (2 * CL * ((p.b : ℝ)⁻¹) ^ (2 * j)) :=
    fun q f => ENNReal.ofReal_le_ofReal (cj_sup hB q f)
  have hT := Texp_ne_top (a := 1 * cL) (by positivity)
  have hs : ∀ q, Summable fun e => |Cj J q e| := fun q =>
    summable_of_tsum_ofReal_ne_top _ (fun _ => abs_nonneg _)
      (ne_top_of_le_ne_top (by finiteness) (hR q))
  have hsumJ := hsum_of 0 J 𝓕 (body_le hcL hCL hB) ENNReal.ofReal_ne_top
    (body_col_ne_top hb1 hcL hB) hW ENNReal.ofReal_ne_top
  rw [symbol_eq_Hs hF ks v Xs hsumJ hM ENNReal.ofReal_ne_top hR (by finiteness) hL (by finiteness) hW
    ENNReal.ofReal_ne_top]
  have hH := summable_Hs J 𝓕 ks v Xs hs
    (summable_aT J 𝓕 ks v Xs hR (by finiteness) hL (by finiteness) hW ENNReal.ofReal_ne_top)
  have hWreal : ∀ q, Summable (fun x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = q} => ‖𝓕 x.1‖) ∧
      ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = q}, ‖𝓕 x.1‖ ≤ Wr := fun q =>
    (@Lib.Series.real_of_ennreal_tsum _ _ (fun _ => ContinuousMultilinearMap.opNorm_nonneg _) _ hWr)
      (by simp only [Lib.Series.coe_nnnorm_real']; exact hW q)
  refine (norm_tsum_Hs_le hJ h𝓕 ks v Xs hs hH (κ := keyC C p.r * ((p.b : ℝ)⁻¹) ^ (2 * j))
    (fun pl d k => curl_key hb hcL hB0 hBj hC hB hAl hr pl d k) hWreal).trans (le_of_eq ?_)
  rw [card_cell, Fintype.card_fin]
  push_cast
  have hb0 : (p.b : ℝ) ≠ 0 := by exact_mod_cast (show p.b ≠ 0 by omega)
  rw [symbol_algebra hm hb0 j]
  unfold symC
  ring

end YMFlow.M2.Proofs.ScalingAll

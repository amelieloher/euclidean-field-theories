module

public import YMFlow.M2.Proofs.ScalingAll.One.Part1b
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Series.Series01

/-!
# Part (i) of l.scaling (`PartI`)

l.curls gives `F = 𝓕(curl ·)` with `‖𝓕‖_{ν_Φ} ≤ C_Φ‖F‖_ν`. Then `J^*F(fs) = Σ_ps ∏ curl(J1_{f_s})(p_s) 𝓕(ps)`:
its coefficients are `≤ A b^{-j} ‖F‖_ν` (`sup_bound`), its growth is `Q^j` (`jm_growth_n`), and interpolation gives
the norm decay; the Bloch argument gives the symbol bound (`symbol_bound`).
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

/-- Absolute convergence, translation invariance and the vanishing on gradients, in any degree. -/
theorem jm_basic {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params) (j : ℕ) {m : ℕ}
    {F : Form N (m + 1)} {ν : ℝ} (hν : 0 ≤ ν) (hT : F.TransInv) (hV : F.VanishesOnGrad)
    (hF : F.wnorm ν ≠ ⊤) :
    M2.ScalingAll.AbsConv (jm K.params i j) F ∧ (formPullK (jm K.params i j) F).TransInv ∧
      (formPullK (jm K.params i j) F).VanishesOnGrad := by
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  have hA : M2.ScalingAll.AbsConv (jm K.params i j) F :=
    absConv_of _ F 0 _ _ (body_le hcL hCL (hlift i j)) ENNReal.ofReal_ne_top
      (body_col_ne_top hb1 hcL (hlift i j)) (fun e => fiber_le_wnorm F hν 0 e) hF
  refine ⟨hA, pull_transInv (jm_cov hKm i j) hT, pull_vanishes hA hV (Nat.one_le_pow _ _ hb1)
    (fun ψ hψ => jm_grad hKm hFl hL i j hψ) (jm_le hcL hCL (hlift i j)) fun i' e => ?_⟩
  refine summable_of_tsum_ofReal_ne_top _ (fun x => ContinuousMultilinearMap.opNorm_nonneg _)
    (ne_top_of_le_ne_top hF ?_)
  simp only [Lib.Series.coe_nnnorm_real']
  exact fiber_le_wnorm F hν i' e

theorem rearr_le {S CΦ Cd u W PV PX : ℝ} (hCd : 0 ≤ Cd) (hu : 0 ≤ u) (hW : 0 ≤ W) (hPV : 0 ≤ PV)
    (hPX : 0 ≤ PX) : S * u * (CΦ * W) * PV * PX ≤ (Cd + S * CΦ) * u * W * PV * PX := by
  calc S * u * (CΦ * W) * PV * PX = (S * CΦ) * u * W * PV * PX := by ring
    _ ≤ _ := by gcongr; linarith

theorem fib_of_curls {m : ℕ} {F : Form N (m + 1)} {𝓕 : PForm N (m + 1)} {ν νΦ CΦ : ℝ} (hνΦ : 0 ≤ νΦ)
    (hCΦ : 0 ≤ CΦ) (hF : F.wnorm ν ≠ ⊤) (h𝓕w : 𝓕.wnorm νΦ ≤ ENNReal.ofReal CΦ * F.wnorm ν)
    (q : Plaq ℤ) : ∑' x : {ps : Fin (m + 1) → Plaq ℤ // ps 0 = q}, (‖𝓕 x.1‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (CΦ * (F.wnorm ν).toReal) :=
  (pfiber_le_wnorm _ hνΦ 0 q).trans (h𝓕w.trans (le_of_eq (by
    rw [ENNReal.ofReal_mul hCΦ, ENNReal.ofReal_toReal hF])))

/-- **Part (i) of l.scaling.** -/
theorem part1 {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K)
    (hCu : M2.Curls.Stmt) : M2.ScalingAll.PartI N K.params := by
  intro m hm ν hν
  obtain ⟨Φ, hΦ⟩ := hCu m (by omega)
  obtain ⟨νΦ, CΦ, hνΦ, hCΦ, hΦF⟩ := hΦ ν hν
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  obtain ⟨c0, ν0, C0, -, -, -, hC0, hbody⟩ := body_Kc hKm
  obtain ⟨cS, CS, -, -, hS⟩ := hSym
  have hb3 : 3 ≤ K.params.b := K.three_le_b
  have hbr : (3 : ℝ) ≤ K.params.b := by exact_mod_cast hb3
  have hlog : 0 < Real.log K.params.b := Real.log_pos (by linarith)
  have hr : 2 ≤ K.params.r := le_trans (by norm_num) K.four_le_r
  obtain ⟨θ1, hθ10, hθ1, hθ1L⟩ := Lib.Misc.exists_theta (lam := 2 * Real.log K.params.b)
    (L := Real.log (max 1 CL)) (by positivity) (Real.log_nonneg (le_max_left _ _))
  have hLg : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.log (max 1 (CL * (K.params.b : ℝ) ^ 4)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  obtain ⟨θ, hθ0, hθ, hθL⟩ := Lib.Misc.exists_theta hlog hLg
  have hν'' : 0 < min ν (cL / 2) := lt_min hν (half_pos hcL)
  set ν'' := min ν (cL / 2)
  set A1 := supA CL cL θ1 m * CΦ
  have hA1 : 0 ≤ A1 := mul_nonneg (supA_nonneg hCL.le m) hCΦ.le
  set A2 := (Real.exp (cL / 2) * (4 * (Texp (cL / 2)).toReal)) ^ (m + 1)
  set T := (4 * Texp (ν'' * θ / 2 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1)
  have hTt : T ≠ ⊤ := by
    have := Texp_ne_top (a := ν'' * θ / 2 / ((m + 1 : ℕ) : ℝ)) (by positivity); finiteness
  set Cd := A1 ^ (1 - θ) * A2 ^ θ * T.toReal + 1
  have hCd : 0 < Cd := by positivity
  set Cs := symC C0 K.params.r m * CΦ
  have hCs : 0 ≤ Cs := mul_nonneg (symC_nonneg hC0.le _ _) hCΦ.le
  refine ⟨Real.log K.params.b / 2, ν'' * θ / 2, Cd + Cs, by positivity, by positivity,
    add_pos_of_pos_of_nonneg hCd hCs, fun j J hJ F hT hV hF => ?_⟩
  obtain ⟨i, rfl⟩ := mem_JFam_iff.1 hJ
  obtain ⟨hA, hTG, hVG⟩ := jm_basic hKm hFl hL i j hν.le hT hV hF
  obtain ⟨h𝓕T, hfac, h𝓕w, -⟩ := hΦF N F hT hF hV (fun h => absurd h (by omega))
  have hW0 : 0 ≤ (F.wnorm ν).toReal := ENNReal.toReal_nonneg
  have hWf := fib_of_curls hνΦ.le hCΦ.le hF h𝓕w
  have hsup : ∀ fs, ‖formPullK (jm K.params i j) F fs‖ ≤
      A1 * (Real.exp (Real.log K.params.b))⁻¹ ^ j * (F.wnorm ν).toReal := fun fs => by
    rw [Real.exp_log (by positivity)]
    exact (sup_bound hb3 hcL hCL (hlift i j) hm hfac (by positivity) hWf hθ10 hθ1 hθ1L fs).trans
      (le_of_eq (by ring))
  have hgrow := jm_growth_n hcL hCL hlift hν''.le (min_le_left _ _) (min_le_right _ _) i j (m + 1)
    F hF
  have hI := wnorm_interp _ hθ0 (by linarith) (by positivity) hsup hgrow
    (fun e i' => fiber_exp_le (by positivity) i' e)
  refine ⟨hA, hTG, hVG, ?_, fun ks v Xs => ?_⟩
  · refine hI.trans ?_
    conv_rhs => rw [← ENNReal.ofReal_toReal hF]
    have hA2 : 0 ≤ A2 := by have := ENNReal.toReal_nonneg (a := Texp (cL / 2)); positivity
    refine (decay_final1 hA1 hA2 hW0 hlog hθ0 hθ hθL hTt j).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hCs) (Real.exp_pos _).le)) _
  · obtain ⟨G0, hG0⟩ := hbody i 0
    obtain ⟨Gj, hGj⟩ := hbody i j
    refine (symbol_bound K.b_odd hcL hCL (hlift i j) hG0 hGj hC0.le (hS j).2.1 hr (jm_cov hKm i j)
      (by omega) hfac h𝓕T (by positivity) hWf ks v Xs).trans ?_
    exact rearr_le hCd.le (by positivity) hW0 (by positivity) (by positivity)

end YMFlow.M2.Proofs.ScalingAll

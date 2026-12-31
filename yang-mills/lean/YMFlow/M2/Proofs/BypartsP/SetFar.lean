module

public import YMFlow.M2.Proofs.BypartsP.Total
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor29

/-!
# BypartsP, helper: the a priori bound of `P̃` as a function of `β` alone

On the support of `χ̂` (fields vanishing on the tree): `|P̃_{e'}(Â, B)| ≤ Pm(β)`, with the bound
`PmB` of `P` (`R_Y ≤ ℓ^D`), the bound `n C_Y (1 + 2ℓ^{2D+7})^{n+2}` of `∂Σ s^jY_j` and the bound
`dim · CR(2D+8, 1/2)` of `∂𝓡` (`|Â| ≤ 2ℓ^{2D+7} ≤ ℓ^{2D+8}`, `β^{-u+1/2} ≤ 1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Metric Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

/-- `PmB` with `R_Y` replaced by its upper bound `ℓ^D`. -/
def PmBb (cM Col : ℝ) (b : ℕ) (D β : ℝ) : ℝ :=
  cM⁻¹ * (2 * Real.log β ^ (2 * D + 7) * Lib.Laplace.cnt ((Real.log β ^ D + 1) * b) +
    Col * (Real.log β ^ D * Lib.Laplace.cnt (Real.log β ^ D)))

/-- The bound of `P̃` as a function of `β`. -/
def Pmb (cM Col : ℝ) (b : ℕ) (D : ℝ) (n : ℕ) (CY MR β : ℝ) : ℝ :=
  PmBb cM Col b D β + n * (CY * (1 + 2 * Real.log β ^ (2 * D + 7)) ^ (n + 2)) + MR

theorem cnt_nonneg {r : ℝ} (h0 : 0 ≤ r) : 0 ≤ Lib.Laplace.cnt r := by
  unfold Lib.Laplace.cnt; positivity

theorem RY_le (S : EventSetting F m hm1 c₁ χ₀ D) : (S.RY : ℝ) ≤ Real.log (F.βs m) ^ D := by
  have := S.RY_hi
  have : (0 : ℝ) ≤ S.RY := Nat.cast_nonneg _
  linarith

theorem PmB_le_PmBb (S : EventSetting F m hm1 c₁ χ₀ D) {cM Col : ℝ} (hcM : 0 < cM) (hCol : 0 ≤ Col)
    (hL : 0 < Real.log (F.βs m)) :
    Lib.Laplace.PmB S cM Col ≤ PmBb cM Col K.b D (F.βs m) := by
  have hR := RY_le S
  have h7 := (Lib.Graphs.L7_pos S hL).le
  have hLD : 0 ≤ Real.log (F.βs m) ^ D := Real.rpow_nonneg hL.le _
  unfold Lib.Laplace.PmB PmBb
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hcM.le)
  have h1 : Lib.Laplace.cnt (((S.RY + 1) * K.b : ℕ) : ℝ) ≤ Lib.Laplace.cnt ((Real.log (F.βs m) ^ D + 1) * K.b) := by
    refine Lib.Laplace.cnt_mono (Nat.cast_nonneg _) ?_
    push_cast
    gcongr
  have h2 : Lib.Laplace.cnt (S.RY : ℝ) ≤ Lib.Laplace.cnt (Real.log (F.βs m) ^ D) := Lib.Laplace.cnt_mono (Nat.cast_nonneg _) hR
  have h0 := cnt_nonneg (r := (S.RY : ℝ)) (Nat.cast_nonneg _)
  have h0' := cnt_nonneg (r := (((S.RY + 1) * K.b : ℕ) : ℝ)) (Nat.cast_nonneg _)
  unfold Lib.Misc.L7
  gcongr

theorem two_L7_le (S : EventSetting F m hm1 c₁ χ₀ D) (hL2 : 2 ≤ Real.log (F.βs m)) :
    2 * Lib.Misc.L7 S ≤ Real.log (F.βs m) ^ (2 * D + 8) := by
  have hl : 0 < Real.log (F.βs m) := by linarith
  rw [show 2 * D + 8 = (2 * D + 7) + 1 by ring, Real.rpow_add_one hl.ne']
  have := (Lib.Graphs.L7_pos S hl).le
  unfold Lib.Misc.L7 at this ⊢
  nlinarith

/-- **The bound of `P̃` on the support of `χ̂`.** -/
theorem norm_Ptil_le (S : EventSetting F m hm1 c₁ χ₀ D) (hN : 0 < N) (hc₁ : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (hL2 : 2 ≤ Real.log (F.βs m))
    (W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj) {u : ℝ} (hu : 1 / 2 ≤ u)
    {CR : ℝ → ℝ → ℝ} (hDat : DataOfOrderWith K q W u CR) (hPer : Remainder.Periodisation N ε K)
    (hc : 0 < c) (H : HaarChart N) (n : ℕ)
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel).PosDef) {cM : ℝ}
    (hcM0 : 0 < cM) (hcM : ∀ y, cM * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ((stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)⁻¹ *ᵥ y))
    {Col : ℝ} (hCol0 : 0 ≤ Col) (hCol : ∀ f, ∑ e'' : FreeT K.b (F.side m),
      |jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel e''.1 f| ≤ Col)
    {CY : ℝ} (hCY0 : 0 ≤ CY)
    (hCY : ∀ (e' : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)) (j : ℕ), j ≤ n → ∀ L : Lie N →L[ℝ] ℝ,
      HasFDerivAt (fun X => torusYj K (W F m hm1.prev) H j (A + atLink e' X) B) L 0 →
      ∀ Z, |L Z| ≤ CY * (1 + ‖((A, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2) * ‖Z‖)
    (V : F.Coarse m) (e' : FreeT K.b (F.side m)) (U : F.Fine m)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (h0 : Lib.Misc.chiHat_Hessian S U ≠ 0) :
    ‖Ptil (F := F) (W F m hm1.prev 0).kernel (Yfun (W F m hm1.prev) H n S.s hm1.prev (S.Bfld V))
        (S.Bfld V) e'.1 (Lib.Misc.Ahat S U)‖ ≤
      Pmb cM Col K.b D n CY (Fintype.card (LieIdx N) * max (CR (2 * D + 8) (1 / 2)) 0) (F.βs m) := by
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hL1 : 1 ≤ Real.log (F.βs m) := by linarith
  have h7 := Lib.Graphs.L7_pos S hL
  have hβ1 : 1 ≤ F.βs m := by linarith [Lib.Misc.three_le_beta hm1.prev]
  have hs := Lib.Graphs.s_pos S
  have hs1 : S.s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
  have hRs : ContDiff ℝ 1 (remainderR F m hm1.prev (W F m hm1.prev)) :=
    (Lib.Taylor.contDiff_of_smoothSlices (hPer q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hA : ∀ e, ‖Lib.Misc.Ahat S U e‖ < 2 * Lib.Misc.L7 S := Lib.Graphs.norm_Ahat_lt_of_chiHat S hχ hL h0
  have hAB : ‖((Lib.Misc.Ahat S U, S.Bfld V) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖ ≤ 2 * Lib.Misc.L7 S := by
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => (hA e).le) ?_
    exact (norm_Bfld_le S hL1 V).trans (by linarith)
  set MR := Fintype.card (LieIdx N) * (max (CR (2 * D + 8) (1 / 2)) 0 * F.βs m ^ (-u + 1 / 2))
  have hpow : F.βs m ^ (-u + 1 / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by linarith)
  have hpow0 : 0 ≤ F.βs m ^ (-u + 1 / 2) := Real.rpow_nonneg (by linarith) _
  have hMR0 : 0 ≤ MR := by positivity
  have hMR : MR ≤ Fintype.card (LieIdx N) * max (CR (2 * D + 8) (1 / 2)) 0 := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_of_le_one_right (le_max_right _ _) hpow
  have hR : ∀ Z, |fderiv ℝ (fun Y => remainderR F m hm1.prev (W F m hm1.prev) (Lib.Misc.Ahat S U + atLink e'.1 Y))
      0 Z| ≤ MR * ‖Z‖ := fun Z =>
    Lib.Taylor.dR_bound hPer W hDat (by linarith [S.six_le_D]) (by norm_num) F m hm1.prev (Lib.Misc.Ahat S U)
      (fun e => (hA e).le.trans (two_L7_le S hL2)) e'.1 Z
  have h1 := norm_Pf_le S hN hc₁ hχ hL hPD hcM0 hcM hCol0 hCol V e' U hU h0
  have h2 := norm_coordGrad_Yfun_le hc H n (W F m hm1.prev) hm1 hs.le hs1 hCY0 hCY hRs (Lib.Misc.Ahat S U) e'.1
    hMR0 hR (S.Bfld V)
  have h3 := PmB_le_PmBb S hcM0 hCol0 hL
  unfold Ptil Pmb
  refine (norm_add_le _ _).trans ?_
  have h4 : (n : ℝ) * (CY * (1 + ‖((Lib.Misc.Ahat S U, S.Bfld V) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2)) ≤
      n * (CY * (1 + 2 * Real.log (F.βs m) ^ (2 * D + 7)) ^ (n + 2)) := by
    have : 1 + ‖((Lib.Misc.Ahat S U, S.Bfld V) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖ ≤
        1 + 2 * Real.log (F.βs m) ^ (2 * D + 7) := by unfold Lib.Misc.L7 at hAB; linarith
    gcongr
  linarith

end YMFlow.M2.Proofs.BypartsP

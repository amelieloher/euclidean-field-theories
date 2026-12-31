module

public import YMFlow.M1.Proofs.Byparts.Split
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc27

/-!
# Byparts, helper: geometry and counting for the split

The near links (`|e - e'| ≤ ℓ⁵`) lie in `bY` at distance `≥ (R_Y - 1)b - R_f` from its complement; the
sums of `|Γ(e,e')|` over the near and the far links; the a priori bound of `P` on the support of `χ̂`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem norm_Pf_le (hN : 0 < N) (hc₁ : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef) {c : ℝ}
    (hc : 0 < c) (hcM : ∀ y, c * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ((stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev))⁻¹ *ᵥ y))
    {Col : ℝ} (hCol0 : 0 ≤ Col) (hCol : ∀ f, ∑ e'' : FreeT K.b (F.side m),
      |jmapT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) e''.1 f| ≤ Col)
    (V : F.Coarse m) (e' : FreeT K.b (F.side m)) (U : F.Fine m)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (h0 : Lib.Misc.chiHat_Hessian S U ≠ 0) :
    ‖Pf F m hm1 (Lib.Misc.Ahat S U) (S.Bfld V) e'.1‖ ≤ Lib.Laplace.PmB S c Col := by
  have h1 := Lib.Misc.norm_Pfield_crude hPD hc hcM (Lib.Misc.Ahat S U) (S.Bfld V)
    (fun e he => Lib.Graphs.Ahat_tree S hN hc₁ hU e he) e' hCol
  have h2 := Lib.Graphs.sum_Ahat_le S hχ hL U h0
  have h3 := Lib.Graphs.sum_Bfld_le S V
  unfold Lib.Laplace.PmB Lib.Laplace.cnt
  rw [le_inv_mul_iff₀ hc]
  refine h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left h3 hCol0))

end YMFlow.M1.Byparts

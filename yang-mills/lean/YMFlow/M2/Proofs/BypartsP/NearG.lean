module
public import YMFlow.M2.Proofs.BypartsP.Far
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc27
public import YMFlow.Lib.Taylor.Taylor07

/-!
# BypartsP, helper: the geometry of the near links and the a priori bound of `P̃`

Copied from M1 `Byparts.Near` (the kernel `K` of the data in place of `K̃_m`), with the bound of
`∂_{e'}(Σ_{j≥1} s^jY_j + 𝓡)` added.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

theorem norm_Pf_le (hN : 0 < N) (hc₁ : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m))
    {Kk : Kern} (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) Kk).PosDef) {c : ℝ}
    (hc : 0 < c) (hcM : ∀ y, c * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ((stepMatT K.params (F.side (m + 1)) (F.side m) Kk)⁻¹ *ᵥ y))
    {Col : ℝ} (hCol0 : 0 ≤ Col) (hCol : ∀ f, ∑ e'' : FreeT K.b (F.side m),
      |jmapT K.params (F.side (m + 1)) (F.side m) Kk e''.1 f| ≤ Col)
    (V : F.Coarse m) (e' : FreeT K.b (F.side m)) (U : F.Fine m)
    (hU : ∀ e, inTreeT K.b e → U e = 1) (h0 : Lib.Misc.chiHat_Hessian S U ≠ 0) :
    ‖Lib.Taylor.Pfield K.params (F.side (m + 1)) (F.side m) Kk (Lib.Misc.Ahat S U) (S.Bfld V) e'.1‖ ≤ Lib.Laplace.PmB S c Col := by
  have h1 := Lib.Misc.norm_Pfield_crude hPD hc hcM (Lib.Misc.Ahat S U) (S.Bfld V)
    (fun e he => Lib.Graphs.Ahat_tree S hN hc₁ hU e he) e' hCol
  have h2 := Lib.Graphs.sum_Ahat_le S hχ hL U h0
  have h3 := Lib.Graphs.sum_Bfld_le S V
  unfold Lib.Laplace.PmB Lib.Laplace.cnt
  rw [le_inv_mul_iff₀ hc]
  refine h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left h3 hCol0))

end YMFlow.M2.Proofs.BypartsP

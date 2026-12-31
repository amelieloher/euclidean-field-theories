module

public import YMFlow.M2.Proofs.BypartsP.Major
public import YMFlow.M1.Defs.Event
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Torus
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent06

/-!
# Byparts, helper: the a priori bound of one link

`c|P_{e'}| ≤ Σ_{e''}|A_{e''}| + Col Σ_f |B_f|` (the ℓ² bound of `MatBound` and `√Σx² ≤ Σx`), with
`|A| ≤ 2L₇` on the links of `bY` and `|B| ≤ (log α)^D` on the links of `Y` (their numbers are
polynomial in `R_Y b`). Hence `|Ψ_{e'}| ≤ Fb(P + 1)` and the same for its average: the bound used for
the links far from `e`. Copied from M1 `Byparts.Far`, with any continuous `P̃` in place of `P`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow Matrix
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- `|Ψ_{e'}(U)| ≤ Fb(P + 1)` at a field which is one on the tree. -/
theorem norm_PsiL_le (hχ : CutoffSpec χ₀)
    (hL : 0 < Real.log (F.βs m))
    {f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ} {Fb : ℝ}
    (B : Field (Torus (F.side (m + 1))) (Lie N))
    (hfb : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) →
      |f A B| ≤ Fb ∧ ∀ e', ¬ inTreeT K.b e' → ‖coordGrad (fun A' => f A' B) A e'‖ ≤ Fb)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N)
    (e' : FreeT K.b (F.side m)) {Pm : ℝ} (hPm : 0 ≤ Pm)
    (hP : ∀ U, (∀ e, inTreeT K.b e → U e = 1) → Lib.Misc.chiHat_Hessian S U ≠ 0 → ‖P (Lib.Misc.Ahat S U)‖ ≤ Pm)
    (U : F.Fine m) (hU : ∀ e, inTreeT K.b e → U e = 1) :
    ‖PsiL S (Lib.Misc.fz K.b f B) P e'.1 U‖ ≤ Fb * (Pm + 1) := by
  have hFb : 0 ≤ Fb := (abs_nonneg _).trans (hfb 0 (fun _ _ => rfl) fun _ => by
    simp; linarith [Lib.Graphs.L7_pos S hL]).1
  by_cases h0 : Lib.Misc.chiHat_Hessian S U = 0
  · simp [PsiL, h0]; positivity
  have hb : ∀ e, ‖zeroTree K.b (Lib.Misc.Ahat S U) e‖ ≤ 2 * Lib.Misc.L7 S := fun e =>
    (Lib.Graphs.norm_zeroTree_le _ e).trans (Lib.Graphs.norm_Ahat_lt_of_chiHat S hχ hL h0 e).le
  have hf := hfb _ ((@Lib.Graphs.zeroTree_apply_of_tree _ _ _ (Lib.Misc.Ahat S U))) hb
  have hg : |Lib.Misc.fz K.b f B (Lib.Misc.Ahat S U)| ≤ Fb := hf.1
  have hd : ‖coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S U) e'.1‖ ≤ Fb := by
    rw [Lib.Misc.coordGrad_fz']; exact hf.2 e'.1 e'.2
  have hp := hP U hU h0
  unfold PsiL
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Lib.Graphs.chiHat_nonneg S hχ U)]
  have h1 : ‖Lib.Misc.fz K.b f B (Lib.Misc.Ahat S U) • P (Lib.Misc.Ahat S U) -
      coordGrad (Lib.Misc.fz K.b f B) (Lib.Misc.Ahat S U) e'.1‖ ≤ Fb * (Pm + 1) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (Lib.Misc.fz K.b f B (Lib.Misc.Ahat S U)), norm_nonneg (P (Lib.Misc.Ahat S U))]
  calc Lib.Misc.chiHat_Hessian S U * _ ≤ 1 * (Fb * (Pm + 1)) :=
        mul_le_mul (Lib.Graphs.chiHat_le_one S hχ U) h1 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The average of one far link. -/
theorem enorm_avg_far (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K)
    (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    {f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ} {Fb : ℝ}
    (V : F.Coarse m)
    (hfb : ∀ A, (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ 2 * Lib.Misc.L7 S) →
      |f A (S.Bfld V)| ≤ Fb ∧
        ∀ e', ¬ inTreeT K.b e' → ‖coordGrad (fun A' => f A' (S.Bfld V)) A e'‖ ≤ Fb)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N)
    (e' : FreeT K.b (F.side m)) {Pm : ℝ} (hPm : 0 ≤ Pm)
    (hP : ∀ U, (∀ e, inTreeT K.b e → U e = 1) → Lib.Misc.chiHat_Hessian S U ≠ 0 → ‖P (Lib.Misc.Ahat S U)‖ ≤ Pm) :
    ‖∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) P e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
      ENNReal.ofReal (Fb * (Pm + 1)) := by
  haveI := ((hA F m hm1).2.1 V).1
  have h := norm_integral_le_of_norm_le_const ((Lib.Resolvent.ae_treeOne S hD V).mono fun p hp =>
    norm_PsiL_le S hχ hL (S.Bfld V) hfb P e' hPm hP _ hp)
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  simp

end YMFlow.M2.Proofs.BypartsP

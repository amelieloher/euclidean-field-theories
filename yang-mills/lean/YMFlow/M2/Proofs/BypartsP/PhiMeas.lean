module

public import YMFlow.M2.Proofs.BypartsP.KMeas
import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Taylor.Taylor38

/-!
# BypartsP, helper: the left side of (e.byparts) is a Borel function of `V`

The average of `g₂` equals that of the jointly Borel `g₂'` with `∂_{e'}f` replaced by `∂_{e'}f(zeroTree ·)`
(`A(·,V)` vanishes on the tree a.s.); `Y_j` are jointly smooth in `(A,B)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

variable {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ}

theorem continuous_Yfun_pair (hc : 0 < c) (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N)
    (n : ℕ) (s : ℝ) (hm1 : F.Def (m + 1)) (hRs : Continuous (remainderR F m hm1.prev W)) :
    Continuous (fun p : Field (Torus (F.side (m + 1))) (Lie N) × Field (Torus (F.side m)) (Lie N) =>
      Yfun W H n s hm1.prev p.1 p.2) := by
  unfold Yfun
  exact (continuous_finsetSum _ fun j _ => continuous_const.mul
    ((Lib.Taylor.contDiff_Yj_pair K H hc W (F.side_succ hm1) j).continuous.comp
      (continuous_snd.prodMk continuous_fst))).add (hRs.comp continuous_snd)

theorem measurable_avg_g1 (hA : CondLaw.PartA N ε K) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀)
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hfm : Measurable fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      f p.1 p.2)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ) (e : Link (Torus (F.side m))) :
    Measurable fun V => S.avg (fun A B => f A B • (A e - applyJT J B e)) V := by
  refine measurable_avg hA hc hχ.1.continuous S _ (hfm.smul ?_)
  refine (measurable_pi_apply e).comp measurable_fst |>.sub ?_
  unfold applyJT
  exact Finset.measurable_sum _ fun f' _ => by fun_prop

theorem avg_g2_eq (hD : CondLaw.PartD N ε K) (hN : 0 < N) (hc : LogRadius N c₁)
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (Y : Field (Torus (F.side (m + 1))) (Lie N) → Field (Torus (F.side m)) (Lie N) → ℝ)
    (e' : FreeT K.b (F.side m)) (V : F.Coarse m) :
    S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1 - f A B • coordGrad (Y B) A e'.1) V =
      S.avg (fun A B => coordGrad (Lib.Misc.fz K.b f B) A e'.1 - f A B • coordGrad (Y B) A e'.1) V := by
  unfold EventSetting.avg
  refine integral_congr_ae ((Lib.Resolvent.ae_treeOne S hD V).mono fun p hp => ?_)
  have hA0 : ∀ e, inTreeT K.b e → S.Afld p.1 V e = 0 := fun e he => Lib.Graphs.Ahat_tree S hN hc hp e he
  beta_reduce
  rw [Lib.Misc.coordGrad_fz f (S.Bfld V) hA0 e']

theorem measurable_avg_g2 (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) {Fb : ℝ}
    (hf : Byparts.FunHyp S f Fb)
    (Y : Field (Torus (F.side (m + 1))) (Lie N) → Field (Torus (F.side m)) (Lie N) → ℝ)
    (hYc : Continuous fun p : Field (Torus (F.side (m + 1))) (Lie N) × Field (Torus (F.side m)) (Lie N) =>
      Y p.1 p.2) (hYd : ∀ B, ContDiff ℝ 1 (Y B)) (e' : FreeT K.b (F.side m)) :
    Measurable fun V => S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1 -
      f A B • coordGrad (Y B) A e'.1) V := by
  have hfm : Measurable fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
      f p.1 p.2 := hf.1
  have hG1 : Measurable fun p : Field (Torus (F.side m)) (Lie N) ×
      Field (Torus (F.side (m + 1))) (Lie N) => coordGrad (Lib.Misc.fz K.b f p.2) p.1 e'.1 := by
    have hG : Measurable fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
        Lib.Misc.fz K.b f p.2 p.1 :=
      hfm.comp ((Lib.Graphs.measurable_zeroTree.comp measurable_fst).prodMk measurable_snd)
    have hd : ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) (A : Field (Torus (F.side m)) (Lie N)),
        DifferentiableAt ℝ (fun X => Lib.Misc.fz K.b f B (A + atLink e'.1 X)) 0 := fun B A =>
      ((hf.2.1 B).comp (Lib.Taylor.contDiff_add_atLink A e'.1)).differentiable one_ne_zero 0
    exact Lib.Misc.measurable_coordGrad_of' (Lib.Misc.fz K.b f) hG e'.1 hd
  have hG2 : Measurable fun p : Field (Torus (F.side m)) (Lie N) ×
      Field (Torus (F.side (m + 1))) (Lie N) => coordGrad (Y p.2) p.1 e'.1 := by
    exact Lib.Misc.measurable_coordGrad_of' Y (hYc.measurable.comp measurable_swap) e'.1
      (fun B A => ((hYd B).comp (Lib.Taylor.contDiff_add_atLink A e'.1)).differentiable one_ne_zero 0)
  have h2 := funext (avg_g2_eq hD hN hc S f Y e')
  rw [h2]
  exact measurable_avg hA hc hχ.1.continuous S _ (hG1.sub (hfm.smul hG2))

/-- **The function `Φ` of the statement is Borel.** -/
theorem measurable_Phi (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) {Fb : ℝ}
    (hf : Byparts.FunHyp S f Fb)
    (Y : Field (Torus (F.side (m + 1))) (Lie N) → Field (Torus (F.side m)) (Lie N) → ℝ)
    (hYc : Continuous fun p : Field (Torus (F.side (m + 1))) (Lie N) × Field (Torus (F.side m)) (Lie N) =>
      Y p.1 p.2) (hYd : ∀ B, ContDiff ℝ 1 (Y B))
    (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ) (e : Link (Torus (F.side m))) :
    Measurable fun V => ‖S.avg (fun A B => f A B • (A e - applyJT J B e)) V -
      ∑ e' : FreeT K.b (F.side m), Γ e e'.1 • S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1 -
        f A B • coordGrad (Y B) A e'.1) V‖ :=
  ((measurable_avg_g1 hA hc hχ S f hf.1 J e).sub (Finset.measurable_sum _ fun e' _ =>
    (measurable_avg_g2 hA hD hN hc hχ S f hf Y hYc hYd e').const_smul (Γ e e'.1))).norm

end YMFlow.M2.Proofs.BypartsP

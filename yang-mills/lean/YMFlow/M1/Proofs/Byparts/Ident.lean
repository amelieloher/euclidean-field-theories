module

public import YMFlow.M1.Proofs.Byparts.Link
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Taylor.Taylor07

/-!
# Byparts, helper: the left side as a sum over the free links

Almost surely under `P̃_V` the gauge-fixed field `U'` is one on the tree (Statement 6.7(d)), so `Â(U')`
vanishes on the tree, `f(Â, B) = f_z(Â)` with `f_z = f(zeroTree ·, B)`, the same for the coordinate
gradients at the free links, and `Â_e - (J^Λ B)_e = Σ_{e'} Γ^Λ(e,e') P_{e'}` (`sum_gamma_Pfield`). Hence
`lhs(V) = Σ_{e'} Γ^Λ(e,e') 𝓔_V[Ψ_{e'}(U')]`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Byparts

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The pointwise identity at a field which vanishes on the tree. -/
theorem pointwise_eq (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (e : FreeT K.b (F.side m)) (r : ℝ)
    {A : Field (Torus (F.side m)) (Lie N)} (hA : ∀ e, inTreeT K.b e → A e = 0) :
    r • (f A B • (A e.1 - F.JL m hm1 B e.1)) = ∑ e' : FreeT K.b (F.side m),
      F.GammaL m hm1 e.1 e'.1 • (r • (Lib.Misc.fz K.b f B A • Pf F m hm1 A B e'.1)) := by
  have h1 := Lib.Taylor.sum_gamma_Pfield hPD A B hA e
  have h2 : f A B = Lib.Misc.fz K.b f B A := by simp only [Lib.Misc.fz, Lib.Graphs.zeroTree_eq_self hA]
  rw [h2]
  unfold Flow.JL
  rw [← h1, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  unfold Flow.GammaL Pf
  rw [smul_comm (Lib.Misc.fz K.b f B A), smul_comm r]

/-- **The left side as a sum over the free links.** -/
theorem lhs_eq (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hN : 0 < N)
    (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (hPD : (stepMatT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev)).PosDef)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (V : F.Coarse m) (hg : ContDiff ℝ 1 (Lib.Misc.fz K.b f (S.Bfld V))) (e : FreeT K.b (F.side m)) :
    Byparts.lhs S f e.1 V = ∑ e' : FreeT K.b (F.side m), F.GammaL m hm1 e.1 e'.1 •
      ∫ p, PsiL S (Lib.Misc.fz K.b f (S.Bfld V)) (S.Bfld V) e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V) := by
  have hz : ∀ᵐ p ∂(F.condLaw m hm1 V), ∀ e, inTreeT K.b e → Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1) e = 0 :=
    (Lib.Resolvent.ae_treeOne S hD V).mono fun p hp e he => Lib.Graphs.Ahat_tree S hN hc hp e he
  have hX : ∀ e' : FreeT K.b (F.side m), Integrable (fun p => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
      (Lib.Misc.fz K.b f (S.Bfld V) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • Pf F m hm1 (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) (S.Bfld V) e'.1)) (F.condLaw m hm1 V) :=
    fun e' => Lib.Graphs.integrable_chi_comp S hA hc hχ hL V (h := fun A => Lib.Misc.fz K.b f (S.Bfld V) A • Pf F m hm1 A (S.Bfld V) e'.1)
      (hg.continuous.smul (Lib.Taylor.continuous_Pfield _ _))
  have hY : ∀ e' : FreeT K.b (F.side m), Integrable (fun p => Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
      coordGrad (Lib.Misc.fz K.b f (S.Bfld V)) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1) (F.condLaw m hm1 V) :=
    fun e' => Lib.Graphs.integrable_chi_comp S hA hc hχ hL V
      (h := fun A => coordGrad (Lib.Misc.fz K.b f (S.Bfld V)) A e'.1) (Lib.Misc.continuous_coordGrad hg e'.1)
  have h1 : S.avg (fun A B => f A B • (A e.1 - F.JL m hm1 B e.1)) V =
      ∑ e' : FreeT K.b (F.side m), F.GammaL m hm1 e.1 e'.1 • ∫ p, Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) •
        (Lib.Misc.fz K.b f (S.Bfld V) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) • Pf F m hm1 (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) (S.Bfld V) e'.1) ∂(F.condLaw m hm1 V) := by
    unfold EventSetting.avg
    refine (integral_congr_ae (hz.mono fun p hp =>
      pointwise_eq hPD f (S.Bfld V) e (Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1)) hp)).trans ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun e' _ => integral_smul _ _
    · intro e' _
      have := (hX e').smul (F.GammaL m hm1 e.1 e'.1)
      rw [Pi.smul_def] at this
      exact this
  have h2 : ∀ e' : FreeT K.b (F.side m),
      S.avg (fun A B => coordGrad (fun A' => f A' B) A e'.1) V =
        ∫ p, Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • coordGrad (Lib.Misc.fz K.b f (S.Bfld V)) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1 ∂(F.condLaw m hm1 V) :=
    fun e' => integral_congr_ae (hz.mono fun p hp => by
      show Lib.Misc.chiHat_Hessian S (Lib.Misc.Uprime S V p.1) • coordGrad (fun A' => f A' (S.Bfld V)) (Lib.Misc.Ahat S (Lib.Misc.Uprime S V p.1)) e'.1 = _
      rw [Lib.Misc.coordGrad_fz f (S.Bfld V) hp e'])
  unfold Byparts.lhs
  rw [h1]
  simp_rw [h2]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← smul_sub, ← integral_sub (hX e') (hY e')]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [PsiL, smul_sub]

end YMFlow.M1.Byparts

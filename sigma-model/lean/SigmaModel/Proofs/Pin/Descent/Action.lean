module

public import SigmaModel.Proofs.Pin.Descent.Rotation
public import SigmaModel.Proofs.Loc.ActionDerivative.Ambient
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import SigmaModel.Proofs.Loc.History.Marginals

/-! The reverse action decomposition on the finite history, L4320–L4325. -/

@[expose] public section

namespace SigmaModel.PinDescent

open Bg
open Classical
open MeasureTheory

noncomputable section

variable {X : TorusChain} {n J : ℕ}

/-- Regular action data for the history. -/
structure ActionData (X : TorusChain) (n J : ℕ) where
  g : ℕ → StepGrid
  b : ℕ → ℝ
  β : ℝ
  A : ℕ → ℝ
  hn : 2 ≤ n
  regular : ∀ j < J, (g j).IsRegular A ∧ 0 < b j
  smooth : ∀ i : Fin (J+1), PinSmooth (X.locAction (n := n) g b β i)

namespace ActionData

variable (S : ActionData X n J)

def level (l : Fin (J+1)) (q : X.LocHistory J n) : ℝ :=
  X.locAction S.g S.b S.β l (q l)

def logTrans (l : Fin J) (q : X.LocHistory J n) : ℝ :=
  Real.log (X.locTransition S.g S.b l (q l.castSucc) (q l.succ))

def reverse (l : Fin J) (q : X.LocHistory J n) : ℝ :=
  X.liftReverseAction S.g S.b S.β l (q l.castSucc) (q l.succ)

theorem reverse_eq (l : Fin J) (q : X.LocHistory J n) :
    S.reverse l q = S.level l.castSucc q - S.logTrans l q - S.level l.succ q := rfl

theorem level_smooth (l : Fin (J+1)) :
    PinSmooth (fun r : Config (X.PinSite J) n => S.level l (X.pinHistory r)) := by
  obtain ⟨F, hF, he⟩ := S.smooth l
  refine ⟨fun p => F (fun x => p ⟨l, x⟩), hF.comp (contDiff_pi.mpr fun x => ?_), ?_⟩
  · exact contDiff_apply ℝ (Amb n) _
  · intro q
    exact he (X.pinHistory q l)

theorem logTrans_smooth (l : Fin J) :
    PinSmooth (fun r : Config (X.PinSite J) n => S.logTrans l (X.pinHistory r)) := by
  let T := LocDerivative.ambientTransition (n := n) X (S.g l) (S.b l) l
  have hT : ContDiff ℝ (⊤ : ENat) T :=
    LocDerivative.ambientTransition_smooth X BlockKernel.proof S.hn
      (S.regular l l.isLt).1 (S.regular l l.isLt).2 l
  have hp (z : (X.Grp (l.val+1) → Amb n) × (X.Grp l → Amb n)) : 0 < T z := by
    unfold T LocDerivative.ambientTransition
    have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) S.hn
    exact Finset.prod_pos fun _ _ => LocDerivative.blockKernel_pos hn
      (S.regular l l.isLt).1 _ _ _
  refine ⟨fun p => Real.log (T (fun x => p ⟨l.succ, x⟩, fun x => p ⟨l.castSucc, x⟩)),
    (hT.log fun z => (hp z).ne').comp
      ((contDiff_pi.mpr fun _ => contDiff_apply ℝ (Amb n) _).prodMk
        (contDiff_pi.mpr fun _ => contDiff_apply ℝ (Amb n) _)), fun q => rfl⟩

theorem reverse_smooth (l : Fin J) :
    PinSmooth (fun r : Config (X.PinSite J) n => S.reverse l (X.pinHistory r)) :=
  smooth_sub (smooth_sub (S.level_smooth l.castSucc) (S.logTrans_smooth l))
    (S.level_smooth l.succ)

theorem historyAction_eq :
    X.pinHistoryAction S.g S.b S.β =
      fun r : Config (X.PinSite J) n =>
        S.level (Fin.last J) (X.pinHistory r) + ∑ l, S.reverse l (X.pinHistory r) := by
  funext r
  let q := X.pinHistory r
  have hs := (Fin.sum_univ_succ (fun l => S.level l q)).symm.trans
    (Fin.sum_univ_castSucc (fun l => S.level l q))
  change S.level 0 q - ∑ l, S.logTrans l q =
    S.level (Fin.last J) q + ∑ l, S.reverse l q
  simp only [reverse_eq, Finset.sum_sub_distrib]
  linarith

theorem history_finite : IsFiniteMeasure (X.locHistoryLaw (n := n) S.g S.b S.β J) :=
  LocHistoryProof.history_finite X S.g S.b S.β BlockKernel.proof S.A S.hn S.regular

end ActionData
end
end SigmaModel.PinDescent

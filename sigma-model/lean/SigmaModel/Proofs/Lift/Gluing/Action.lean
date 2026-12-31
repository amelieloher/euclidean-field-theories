module

public import SigmaModel.Defs.Lift.One
public import SigmaModel.Proofs.Lift.Gluing.LocalSum
public import SigmaModel.Proofs.Lift.UncutEquivariance.ActionTrace

/-! Local action terms in LiftGluing, L4018 and L4058. -/

public section

namespace SigmaModel.LiftGluingProof

open LiftGluingTools Classical

variable {n L : ℕ}

/-- The folded spin action is a sum of translates of a single function on the finite patch. -/
theorem action_patch (D : LiftStepData n L) {F : FormClass} (hf : IsForm F D.form)
    (hs : 3 ≤ 1 + Real.log D.strength)
    {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (q : Config G n) :
    spinActionFold T D.localAction q =
      ∑ a : G, (SpinSmoothing.ambientMainPatch D.rules D.level (1 + Real.log D.strength)
        D.strength D.form (fun k => (q (a + T.proj k.val) : Amb n)) +
        D.remainder (fun k => (q (a + T.proj k.val) : Amb n))) := by
  unfold spinActionFold LiftStepData.localAction
  apply Finset.sum_congr rfl
  intro a _
  change spinActionMain D.rules D.level (1 + Real.log D.strength) D.strength D.form
    (T.lift a) (q ∘ T.proj) + _ = _
  rw [← LiftUncut.main_patch_at T D.rules D.level hs D.strength hf (T.lift a) q]
  simp only [map_add, T.proj_lift, spinActionTranslate]

/-- Single-site changes of the local spin action match under equality on the twice-enlarged
patch. -/
theorem action_update_eq (D : LiftStepData n L) {F : FormClass} (hf : IsForm F D.form)
    (hs : 3 ≤ 1 + Real.log D.strength)
    {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (T : Periods G) (U : Periods H)
    (q : Config G n) (v : Config H n) (x : G) (y : H) (u : Sph n)
    (hT : Set.InjOn T.proj (spinActionPatch (1 + Real.log D.strength) 0 : Set Lattice))
    (hU : Set.InjOn U.proj (spinActionPatch (1 + Real.log D.strength) 0 : Set Lattice))
    (h : ∀ p k : spinActionPatch (1 + Real.log D.strength) 0,
      q (x + T.proj (k.val - p.val)) = v (y + U.proj (k.val - p.val))) :
    spinActionFold T D.localAction (Function.update q x u) - spinActionFold T D.localAction q =
      spinActionFold U D.localAction (Function.update v y u) -
        spinActionFold U D.localAction v := by
  classical
  simp only [action_patch D hf hs]
  exact localSum_change_eq (E := Sph n) T U (spinActionPatch (1 + Real.log D.strength) 0)
    hT hU (fun z => SpinSmoothing.ambientMainPatch D.rules D.level
      (1 + Real.log D.strength) D.strength D.form (fun k => (z k : Amb n)) +
        D.remainder (fun k => (z k : Amb n))) q v x y u h

/-- Translating a configuration on a period translates every patch in its local action sum. -/
theorem action_translate (D : LiftStepData n L) {F : FormClass} (hf : IsForm F D.form)
    (hs : 3 ≤ 1 + Real.log D.strength)
    {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (q : Config G n) (a : G) :
    spinActionFold T D.localAction (q ∘ Equiv.addRight a) = spinActionFold T D.localAction q := by
  classical
  rw [action_patch D hf hs, action_patch D hf hs]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  congr 2 <;> funext k <;> simp [add_assoc, add_comm]

end SigmaModel.LiftGluingProof


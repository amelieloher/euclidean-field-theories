module

public import SigmaModel.Defs.Drift.Map

/-!
# Folding a map entry

L2432–L2438. The quadratic kernel fold is the one-lift tensor fold after
multiplication by its two outer directions. Quartic and sextic entries
use the same lift convention directly.
-/

public section

namespace SigmaModel.DriftMapFold

theorem fold_quadratic_entry {d : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) (T : DriftTensors d Lattice) (I : Fin 2 → X) (w : Fin 2 → Amb d) :
    driftFoldTensor P (T.entry 2) I w = (T.fold P).entry 2 I w := by
  let Z := {z : Lattice // P.proj z = I 1}
  let e : (∀ i : Fin 1, {z : Lattice // P.proj z = I i.succ}) ≃ Z :=
    { toFun := fun z => z 0
      invFun := fun z i => by
        have h : i = 0 := Subsingleton.elim _ _
        subst i
        exact z
      left_inv := by
        intro z
        funext i
        have h : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      right_inv := fun _ => rfl }
  change (∑' z : (∀ i : Fin 1, {z : Lattice // P.proj z = I i.succ}),
    T.K (P.lift (I 0)) ((z 0).val) * inner ℝ (w 0) (w 1)) =
      (∑' z : Z, T.K (P.lift (I 0)) z.val) * inner ℝ (w 0) (w 1)
  rw [← tsum_mul_right]
  exact e.tsum_eq (fun z : Z => T.K (P.lift (I 0)) z.val * inner ℝ (w 0) (w 1))

end SigmaModel.DriftMapFold


module

public import SigmaModel.Defs.Drift.Tensors

/-!
# Fold an action vertex before expanding its Wick contractions

L2343 and L2435. Fixing the first occurrence of the diagonal tensor
makes all its other coordinates unrestricted relative displacements.
-/

public section

namespace SigmaModel.DriftMapFold

theorem folded_vertex_sum {X : Type} [AddCommGroup X] [Fintype X]
    {d n : ℕ} (P : Periods X) (T : DriftTensor d Lattice (n + 1))
    (hT : ∀ x I w, T (fun i => x + I i) w = T I w)
    (w : Fin (n + 1) → Amb d) (H : (Fin (n + 1) → X) → ℝ)
    (hs : ∀ x, Summable (fun z : Fin n → Lattice =>
      T (Fin.cons 0 z) w * H (Fin.cons x (fun j => x + P.proj (z j))))) :
    (∑ I : Fin (n + 1) → X, driftFoldTensor P T I w * H I) =
      ∑ x : X, ∑' z : Fin n → Lattice,
        T (Fin.cons 0 z) w * H (Fin.cons x (fun j => x + P.proj (z j))) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  let p (z : Fin n → Lattice) (i : Fin n) := x + P.proj (z i)
  let f (z : Fin n → Lattice) := T (Fin.cons 0 z) w * H (Fin.cons x (p z))
  have hf : Summable f := hs x
  change (∑ y : Fin n → X, driftFoldTensor P T (Fin.cons x y) w * H (Fin.cons x y)) =
    ∑' z, f z
  rw [← (hf.hasSum.tsum_fiberwise p).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  let V := (i : Fin n) → {z : Lattice // P.proj z = y i}
  let e : p ⁻¹' {y} ≃ V :=
    { toFun := fun z i => ⟨P.lift x + z.val i, by
        rw [map_add, P.proj_lift]
        exact congrFun (show p z.val = y from z.property) i⟩
      invFun := fun z => ⟨fun i => (z i).val - P.lift x, by
        change p (fun i => (z i).val - P.lift x) = y
        funext i
        simp only [p, map_sub, (z i).property, P.proj_lift]
        abel⟩
      left_inv := fun z => Subtype.ext (funext fun i => add_sub_cancel_left _ _)
      right_inv := fun z => funext fun i => Subtype.ext (by
        change P.lift x + ((z i : Lattice) - P.lift x) = (z i : Lattice)
        rw [add_comm, sub_add_cancel]) }
  change (∑' z : V, T (Fin.cons (P.lift x) fun a => (z a : Lattice)) w) *
    H (Fin.cons x y) = _
  rw [← tsum_mul_right, ← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have he : (Fin.cons (P.lift x) fun a => (e z a : Lattice)) =
      fun i => P.lift x + Fin.cons (α := fun _ : Fin (n + 1) => Lattice) 0 z.val i := by
    funext i
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · rfl
  rw [he, hT]
  have hy : p z.val = y := z.property
  simp only [f, hy]

end SigmaModel.DriftMapFold

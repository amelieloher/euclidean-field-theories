module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Counting the boundary layer of a block

For the cutoff in Step 3, the squared profile error comes only
from a strip of width proportional to (g_m^2 ell_j). The
finite cube count gives that strip a fraction proportional to
(g_m^2) of the cube's sites.
-/

namespace Phi44.Proofs.TwoGrad

private theorem card_slice {s : ℕ} (i : Fin 4) (a : Fin s) :
    (Finset.univ.filter fun x : Fin 4 → Fin s => x i = a).card = s ^ 3 := by
  classical
  let e : (Fin 3 → Fin s) ≃ {x : Fin 4 → Fin s // x i = a} :=
    { toFun := fun x => ⟨i.insertNth a x, Fin.insertNth_apply_same (α := fun _ => Fin s) i a x⟩
      invFun := fun x => i.removeNth x.val
      left_inv := fun x => by
        change i.removeNth (i.insertNth (α := fun _ => Fin s) a x) = x
        exact Fin.removeNth_insertNth (α := fun _ => Fin s) i a x
      right_inv := fun x => Subtype.ext (by
        change i.insertNth a (i.removeNth x.val) = x.val
        exact (congrArg (fun a' => i.insertNth a' (i.removeNth x.val)) x.property.symm).trans
          (Fin.insertNth_self_removeNth (α := fun _ => Fin s) i x.val)) }
  simpa only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_subtype] using (Fintype.card_congr e).symm

private theorem card_coord_mem {s : ℕ} (i : Fin 4) (A : Finset (Fin s)) :
    (Finset.univ.filter fun x : Fin 4 → Fin s => x i ∈ A).card = A.card * s ^ 3 := by
  classical
  let face (a : Fin s) := Finset.univ.filter fun x : Fin 4 → Fin s => x i = a
  have he : Finset.univ.filter (fun x : Fin 4 → Fin s => x i ∈ A) = A.biUnion face := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, face]
    exact ⟨fun hx => ⟨x i, hx, rfl⟩, fun ⟨_, ha, heq⟩ => heq.symm ▸ ha⟩
  have hd : Set.PairwiseDisjoint (↑A : Set (Fin s)) face := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun x ha hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact hab (ha'.symm.trans hb')
  rw [he, Finset.card_biUnion hd]
  simp only [face, card_slice, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- At most (8 t s³) sites are at distance less than the integer
width `t` from any of the eight faces of the cube of width `s`. -/
public theorem card_boundary_layer (s t : ℕ) :
    (Finset.univ.filter fun x : Fin 4 → Fin s =>
      ∃ i, (x i).val < t ∨ s - 1 - (x i).val < t).card ≤ 8 * t * s ^ 3 := by
  classical
  let A := Finset.univ.filter fun x : Fin s => x.val < t
  let B := Finset.univ.filter fun x : Fin s => s - 1 - x.val < t
  have hA : A.card ≤ t := by
    rw [← Finset.card_range t]
    apply Finset.card_le_card_of_injOn (f := Fin.val) (t := Finset.range t)
    · intro a ha
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · exact Fin.val_injective.injOn
  have hB : B.card ≤ t := by
    rw [← Finset.card_range t]
    apply Finset.card_le_card_of_injOn (f := fun x : Fin s => s - 1 - x.val) (t := Finset.range t)
    · intro a ha
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a _ b _ h
      apply Fin.ext
      change s - 1 - a.val = s - 1 - b.val at h
      have ha := a.isLt
      have hb := b.isLt
      omega
  have hAB : (A ∪ B).card ≤ 2 * t :=
    (Finset.card_union_le A B).trans (by omega)
  let face (i : Fin 4) : Finset (Fin 4 → Fin s) := Finset.univ.filter fun x => x i ∈ A ∪ B
  have he : (Finset.univ.filter fun x : Fin 4 → Fin s =>
        ∃ i, (x i).val < t ∨ s - 1 - (x i).val < t) = Finset.univ.biUnion face := by
    ext x
    simp [face, A, B]
  rw [he]
  refine Finset.card_biUnion_le.trans ?_
  simp only [face, card_coord_mem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  calc
    _ ≤ 4 * (2 * t * s ^ 3) := by gcongr
    _ = _ := by ring

end Phi44.Proofs.TwoGrad

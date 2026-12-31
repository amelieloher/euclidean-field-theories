module

public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel

/-!
# TorusPaths

The coordinate path and its estimates at L2830–L2834, L3826–L3832,
L4121–L4124, L4532–L4537, and L4637–L4640.
-/

public section

open scoped BigOperators

namespace SigmaModel.Bg

namespace PathGeometry

variable {t w : ℕ}

theorem length_coordinatePath (z : Lattice) :
    (coordinatePath z).length = (z 0).natAbs + (z 1).natAbs := by
  simp [coordinatePath]

theorem path_length (x y : Site t w) :
    (coordinatePath (centeredSite (y - x))).length = siteDist x y := by
  rw [length_coordinatePath, dist_centered]

/-- The first `j` steps, with excess steps ignored, in each of the two directions. -/
private def signedCount (a : ℤ) (j : ℕ) : ℤ :=
  if 0 ≤ a then ((min j a.natAbs : ℕ) : ℤ) else -((min j a.natAbs : ℕ) : ℤ)

private theorem offset_coords (z : Lattice) (j : ℕ) :
    pathOffset z j 0 = signedCount (z 0) j ∧
      pathOffset z j 1 = signedCount (z 1) (j - (z 0).natAbs) := by
  by_cases h0 : 0 ≤ z 0 <;> by_cases h1 : 0 ≤ z 1 <;>
    simp [pathOffset, coordinatePath, List.take_append, signedStep, latticeStep,
      signedCount, h0, h1, ← Nat.cast_smul_eq_nsmul ℤ]

private theorem signedCount_full (a : ℤ) (j : ℕ) (h : a.natAbs ≤ j) :
    signedCount a j = a := by
  rw [signedCount, min_eq_right h]
  split <;> omega

private theorem signedCount_bounds (a : ℤ) (j : ℕ) :
    min a 0 ≤ signedCount a j ∧ signedCount a j ≤ max a 0 := by
  unfold signedCount
  split <;> omega

private theorem natAbs_signedCount (a : ℤ) (j : ℕ) :
    (signedCount a j).natAbs = min j a.natAbs := by
  unfold signedCount
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

theorem offset_end (z : Lattice) : pathOffset z (coordinatePath z).length = z := by
  obtain ⟨h0, h1⟩ := offset_coords z (coordinatePath z).length
  rw [length_coordinatePath] at h0 h1 ⊢
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact h0.trans (signedCount_full _ _ (by omega))
  · exact h1.trans (signedCount_full _ _ (by omega))

theorem offset_zero (z : Lattice) : pathOffset z 0 = 0 := rfl

theorem offset_succ (z : Lattice) (j : Fin (coordinatePath z).length) :
    pathOffset z (j + 1) = pathOffset z j + signedStep ((coordinatePath z).get j) := by
  simp only [pathOffset, List.take_succ_eq_append_getElem j.isLt, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton, List.get_eq_getElem]

private theorem centered_signedCount {n : ℕ} (u : ZMod n) (j : ℕ) :
    n = 0 ∨ 2 * signedCount u.valMinAbs j ∈ Set.Ioc (-(n : ℤ)) n := by
  rcases eq_zero_or_neZero n with rfl | hn
  · exact Or.inl rfl
  · have hu := centered_mem_Ioc u
    have hn' := NeZero.pos n
    obtain ⟨hl, hr⟩ := signedCount_bounds u.valMinAbs j
    exact Or.inr ⟨by have := hu.1; omega, by have := hu.2; omega⟩

private theorem center_reduced_offset (d : Site t w) (j : ℕ) :
    centeredSite (reduceSite t w (pathOffset (centeredSite d) j)) =
      pathOffset (centeredSite d) j := by
  obtain ⟨h0, h1⟩ := offset_coords (centeredSite d) j
  exact centered_reduce _ (h0 ▸ centered_signedCount d.1 j)
    (h1 ▸ centered_signedCount d.2 (j - (centeredSite d 0).natAbs))

/-- The vertex at step `j` on the path from `x` to `y`. -/
def pathVertex (x y : Site t w) (j : ℕ) : Site t w :=
  x + reduceSite t w (pathOffset (centeredSite (y - x)) j)

theorem vertex_zero (x y : Site t w) : pathVertex x y 0 = x := by
  simp [pathVertex, offset_zero]

theorem vertex_end (x y : Site t w) :
    pathVertex x y (coordinatePath (centeredSite (y - x))).length = y := by
  rw [pathVertex, offset_end, reduce_centered, add_sub_cancel]

theorem dist_vertex (x y : Site t w) {j : ℕ}
    (hj : j ≤ (coordinatePath (centeredSite (y - x))).length) :
    siteDist x (pathVertex x y j) = j := by
  rw [dist_centered, pathVertex, add_sub_cancel_left, center_reduced_offset]
  obtain ⟨h0, h1⟩ := offset_coords (centeredSite (y - x)) j
  rw [h0, h1, natAbs_signedCount, natAbs_signedCount]
  rw [length_coordinatePath] at hj
  omega

theorem vertex_injective (x y : Site t w) :
    Function.Injective (fun j : Fin ((coordinatePath (centeredSite (y - x))).length + 1) =>
      pathVertex x y j) := by
  intro i j h
  apply Fin.ext
  have hi := dist_vertex x y (Nat.le_of_lt_succ i.isLt)
  have hj := dist_vertex x y (Nat.le_of_lt_succ j.isLt)
  change pathVertex x y i = pathVertex x y j at h
  rw [h] at hi
  exact hi.symm.trans hj

theorem vertex_succ (x y : Site t w) (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    pathVertex x y (j + 1) =
      pathVertex x y j +
        reduceSite t w (signedStep ((coordinatePath (centeredSite (y - x))).get j)) := by
  rw [pathVertex, pathVertex, offset_succ, map_add, add_assoc]

theorem bond_vertices (x y : Site t w)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    let e := pathBond x y j
    if ((coordinatePath (centeredSite (y - x))).get j).2
    then e.1 = pathVertex x y j ∧ e.1 + step t w e.2 = pathVertex x y (j + 1)
    else e.1 = pathVertex x y (j + 1) ∧ e.1 + step t w e.2 = pathVertex x y j := by
  have h := vertex_succ x y j
  rw [reduce_signed] at h
  dsimp only [pathBond]
  split
  · rename_i hj
    rw [ite_eq_left hj] at h
    exact ⟨rfl, h.symm⟩
  · rename_i hj
    rw [ite_eq_right hj, ← sub_eq_add_neg] at h
    exact ⟨h.symm, sub_add_cancel _ _⟩

theorem increment_eq_sub {E : Type*} [AddCommGroup E] (f : Site t w → E) (x y : Site t w)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    pathIncrement f x y j = f (pathVertex x y (j + 1)) - f (pathVertex x y j) := by
  have h := bond_vertices x y j
  dsimp only at h
  dsimp only [pathIncrement]
  split
  · rename_i hj
    rw [ite_eq_left hj] at h
    rw [h.2, h.1]
  · rename_i hj
    rw [ite_eq_right hj] at h
    rw [h.2, h.1, neg_sub]

theorem sum_pathIncrement {E : Type*} [AddCommGroup E] (f : Site t w → E) (x y : Site t w) :
    (∑ j, pathIncrement f x y j) = f y - f x := by
  simp_rw [increment_eq_sub]
  change (∑ j : Fin (coordinatePath (centeredSite (y - x))).length, (fun k : ℕ =>
    f (pathVertex x y (k + 1)) - f (pathVertex x y k)) (j : ℕ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => f (pathVertex x y (k + 1)) - f (pathVertex x y k)),
    Finset.sum_range_sub (fun k => f (pathVertex x y k)), vertex_end, vertex_zero]

end PathGeometry

open PathGeometry

theorem TorusPaths.proof : TorusPaths.Stmt := by
  intro t w x y z l
  refine ⟨path_length x y, vertex_end x y, vertex_injective x y, fun _ hj => dist_vertex x y hj,
    dist_triangle, dist_zero_iff, dist_comm, dist_le_of_reduce x y, dist_step_le, ?_⟩
  intro E _ f
  have hsum := sum_pathIncrement f x y
  have hn := norm_sum_le Finset.univ (fun j => pathIncrement f x y j)
  rw [hsum] at hn
  refine ⟨hsum, hn, (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖pathIncrement f x y j‖))

end SigmaModel.Bg

module

public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# TorusPatchLift

The coherent patch and its forward neighbours at L4016–L4020, L4207–L4209,
and L4521–L4524, and the path to an unchanged site at L3826–L3828.
-/

public section

namespace SigmaModel.Bg

open PathGeometry

variable {t w : ℕ}

private theorem lift_forward_edge (R : ℕ) (o x : Site t w) (i : Fin 2)
    (ht : t = 0 ∨ 2 * R + 1 < t) (hw : w = 0 ∨ 2 * R + 1 < w)
    (hx : siteDist o x ≤ R) :
    centeredSite (x + step t w i - o) = centeredSite (x - o) + latticeStep i := by
  let v := centeredSite (x - o)
  have hr : x + step t w i - o = reduceSite t w (v + latticeStep i) := by
    rw [map_add, reduce_step, show reduceSite t w v = x - o from reduce_centered _]
    exact add_sub_right_comm _ _ _
  have h0 := centered_coord_small o x R hx 0
  have h1 := centered_coord_small o x R hx 1
  have hstep (j : Fin 2) : 0 ≤ latticeStep i j ∧ latticeStep i j ≤ 1 := by
    by_cases h : j = i <;> simp [latticeStep, h]
  rw [hr]
  apply centered_reduce
  · rcases ht with ht | ht
    · exact Or.inl ht
    · obtain ⟨hl, hh⟩ := hstep 0
      right
      change 2 * (centeredSite (x - o) 0 + latticeStep i 0) ∈ Set.Ioc (-(t : ℤ)) t
      constructor <;> omega
  · rcases hw with hw | hw
    · exact Or.inl hw
    · obtain ⟨hl, hh⟩ := hstep 1
      right
      change 2 * (centeredSite (x - o) 1 + latticeStep i 1) ∈ Set.Ioc (-(w : ℤ)) w
      constructor <;> omega

private theorem exists_nearby_outside (D : Finset (Site t w)) (x : Site t w)
    (hex : ∃ y : Site t w, y ∉ D) : ∃ y : Site t w, y ∉ D ∧ siteDist x y ≤ D.card := by
  classical
  have h : ∃ n : ℕ, ∃ y : Site t w, y ∉ D ∧ siteDist x y = n := by
    obtain ⟨y, hy⟩ := hex
    exact ⟨siteDist x y, y, hy, rfl⟩
  obtain ⟨y, hy, hylen⟩ := Nat.find_spec h
  let l := (coordinatePath (centeredSite (y - x))).length
  have hl : l = Nat.find h := (path_length x y).trans hylen
  let enc (j : Fin l) : D :=
    ⟨pathVertex x y j, by
      by_contra hj
      have hd := dist_vertex x y j.isLt.le
      have := Nat.find_min' h ⟨pathVertex x y j, hj, hd⟩
      omega⟩
  have hinj : Function.Injective enc := by
    intro a b hab
    have hv : pathVertex x y (a : ℕ) = pathVertex x y (b : ℕ) := congrArg Subtype.val hab
    have he : a.castSucc = b.castSucc := vertex_injective x y hv
    exact Fin.ext (congrArg (fun j : Fin (l + 1) => j.val) he)
  have hc := Nat.card_le_card_of_injective enc hinj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe] at hc
  exact ⟨y, hy, (path_length x y).symm.le.trans hc⟩

theorem TorusPatchLift.proof : TorusPatchLift.Stmt := by
  intro t w R o ht hw
  refine ⟨fun x => by rw [reduce_centered, add_sub_cancel],
    fun x i hx _ => lift_forward_edge R o x i ht hw hx, exists_nearby_outside⟩

end SigmaModel.Bg

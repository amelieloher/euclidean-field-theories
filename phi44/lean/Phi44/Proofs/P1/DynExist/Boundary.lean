module

public import Phi44.Proofs.P1.DynExist.Source
public import Phi44.Proofs.P1.DynExist.Bridge

/-!
# Sites near the boundary of the box are far from a fixed site
-/

@[expose] public section

namespace Phi44.Proofs.DynExist

theorem nbr_apply (y : Site) (p : Fin 4 × Bool) (k : Fin 4) :
    nbr y p k = y k + (if p.2 then 1 else -1) * (if k = p.1 then 1 else 0) := by
  unfold nbr unitVec
  by_cases h : p.2
  · by_cases hk : k = p.1 <;> simp [h, hk]
  · by_cases hk : k = p.1 <;> simp [h, hk, sub_eq_add_neg]

/-- A site of the box with a neighbour outside the box is at distance `≥ L/2 - 1 - |x|₁` from `x`. -/
theorem le_siteDistOne_of_bdry_ne_zero (L : ℕ) {x y : Site} (h : bdry (torusBox L) y ≠ 0)
    (hy : y ∈ torusBox L) : L / 2 - 1 - siteDistOne x 0 ≤ siteDistOne x y := by
  unfold bdry at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hnot : nbr y p ∉ torusBox L := by
    intro hm
    exact hp (by simp [hm])
  rw [mem_torusBox] at hy hnot
  unfold InTorusBox at hnot
  obtain ⟨k, hk⟩ := not_forall.mp hnot
  have hyk := hy k
  have hnk := nbr_apply y p k
  have hxk : (x k - y k).natAbs ≤ siteDistOne x y :=
    Finset.single_le_sum (f := fun j => (x j - y j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hx0 : (x k - 0).natAbs ≤ siteDistOne x 0 :=
    Finset.single_le_sum (f := fun j => (x j - (0 : Site) j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  split_ifs at hnk <;> omega

end Phi44.Proofs.DynExist

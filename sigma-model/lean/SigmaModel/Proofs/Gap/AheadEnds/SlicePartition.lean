module

public import SigmaModel.Proofs.Gap.Annulus.Geometry

/-!
# Cyclic rectangle slices for GapAheadEnds, P2:L6059–6066

Adjacent slices whose total length is within the period partition the combined slice.
A full-period side can be sliced from any starting coordinate.
-/

public section

namespace SigmaModel.GapAheadEnds

open Gap

variable {w : ℕ}

private theorem val_lt_of_natCast_eq {z : ZMod w} {i l : ℕ}
    (hi : i < l) (hz : (i : ZMod w) = z) : z.val < l := by
  rw [← hz, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt hi

variable [NeZero w]

private theorem mem_sites_iff_values (D : Rectangle w) (x : Site w w) :
    x ∈ D.sites ↔ (x.1 - D.origin.1).val < D.width ∧ (x.2 - D.origin.2).val < D.height := by
  have h0 : D.expand 0 = D := by
    cases D
    simp [Rectangle.expand, Prod.zero_eq_mk]
  have h := GapAnnulus.mem_expand_iff D 0 x
  simp only [h0, Nat.mul_zero, add_zero, Nat.cast_zero, ← Prod.zero_eq_mk, sub_zero] at h
  rw [h]
  constructor
  · rintro ⟨i, hi, j, hj, he⟩
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact ⟨val_lt_of_natCast_eq hi (eq_sub_of_add_eq (by simpa [add_comm] using h₁)),
      val_lt_of_natCast_eq hj (eq_sub_of_add_eq (by simpa [add_comm] using h₂))⟩
  · rintro ⟨hi, hj⟩
    refine ⟨_, hi, _, hj, ?_⟩
    ext <;> simp

private def axisOffset (D : Rectangle w) (axis : Bool) (x : Site w w) : ZMod w :=
  if axis then x.1 - D.origin.1 else x.2 - D.origin.2

private theorem mem_slice_iff (D : Rectangle w) (axis : Bool) (k l : ℕ) (x : Site w w) :
    x ∈ (D.slice axis k l).sites ↔ (axisOffset D axis x - (k : ZMod w)).val < l ∧
      (axisOffset D (!axis) x).val < D.axisLength (!axis) := by
  rw [mem_sites_iff_values]
  cases axis <;> simp [Rectangle.slice, Rectangle.axisLength, axisOffset, sub_sub, and_comm]

private theorem val_sub_natCast_lt (z : ZMod w) {a b : ℕ} (hab : a + b ≤ w) :
    (z - (a : ZMod w)).val < b ↔ a ≤ z.val ∧ z.val < a + b := by
  constructor
  · intro h
    have he : ((a + (z - (a : ZMod w)).val : ℕ) : ZMod w) = z := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  · rintro ⟨ha, hz⟩
    have he : ((z.val - a : ℕ) : ZMod w) = z - (a : ZMod w) := by
      rw [Nat.cast_sub ha, ZMod.natCast_zmod_val]
    rw [← he, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Splitting a slice of length at most one period gives two disjoint adjacent slices. -/
theorem slice_sites_partition (D : Rectangle w) (axis : Bool) (k a b : ℕ) (hab : a + b ≤ w) :
    (D.slice axis k a).sites ∪ (D.slice axis (k + a) b).sites =
        (D.slice axis k (a + b)).sites ∧
      Disjoint (D.slice axis k a).sites (D.slice axis (k + a) b).sites := by
  constructor
  · ext x
    simp only [Finset.mem_union, mem_slice_iff, Nat.cast_add, ← sub_sub,
      val_sub_natCast_lt _ hab]
    omega
  · rw [Finset.disjoint_left]
    intro x
    simp only [mem_slice_iff, Nat.cast_add, ← sub_sub, val_sub_natCast_lt _ hab]
    omega

omit [NeZero w] in
/-- Slicing from zero to the original length returns the original rectangle. -/
theorem slice_zero_axisLength (D : Rectangle w) (axis : Bool) :
    D.slice axis 0 (D.axisLength axis) = D := by
  cases D
  cases axis <;> simp [Rectangle.slice, Rectangle.axisLength, ← Prod.zero_eq_mk]

/-- Every starting position gives the same site set on a full side. -/
theorem slice_full_sites (D : Rectangle w) (axis : Bool) (k : ℕ)
    (h : D.axisLength axis = w) : (D.slice axis k w).sites = D.sites := by
  conv_rhs => rw [← slice_zero_axisLength D axis, h]
  ext x
  simp only [mem_slice_iff, ZMod.val_lt, true_and]

end SigmaModel.GapAheadEnds

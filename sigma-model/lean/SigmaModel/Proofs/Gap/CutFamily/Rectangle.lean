module

public import SigmaModel.Defs.Gap.Rectangles

/-!
# Membership in rectangles, slices and normal boxes (x.gap.rectangle, P2:L5843–5852)

A rectangle is read in the coordinates of one of its axes: `axisPoint axis m n` has the normal
coordinate `m` and the tangential coordinate `n`. No size conditions on the torus.
-/

public section

namespace SigmaModel.GapCutFamily

open Gap

variable {w : ℕ}

/-- The site with normal coordinate `m` and tangential coordinate `n`. -/
@[expose] def axisPoint (axis : Bool) (m n : ℕ) : Site w w :=
  if axis then ((m : ZMod w), (n : ZMod w)) else ((n : ZMod w), (m : ZMod w))

theorem axisPoint_add (axis : Bool) (m n m' n' : ℕ) :
    (axisPoint axis m n : Site w w) + axisPoint axis m' n' = axisPoint axis (m+m') (n+n') := by
  cases axis <;> simp [axisPoint]

theorem axisPoint_not (axis : Bool) (m n : ℕ) :
    (axisPoint (!axis) m n : Site w w) = axisPoint axis n m := by
  cases axis <;> simp [axisPoint]

theorem mem_sites_axis (D : Rectangle w) (axis : Bool) (x : Site w w) :
    x ∈ D.sites ↔
      ∃ m < D.axisLength axis, ∃ n < D.axisLength (!axis), x = D.origin + axisPoint axis m n := by
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  cases axis
  · constructor
    · rintro ⟨m, n, ⟨hm, hn⟩, rfl⟩
      exact ⟨n, hn, m, hm, rfl⟩
    · rintro ⟨m, hm, n, hn, rfl⟩
      exact ⟨n, m, ⟨hn, hm⟩, rfl⟩
  · constructor
    · rintro ⟨m, n, ⟨hm, hn⟩, rfl⟩
      exact ⟨m, hm, n, hn, rfl⟩
    · rintro ⟨m, hm, n, hn, rfl⟩
      exact ⟨m, n, ⟨hm, hn⟩, rfl⟩

theorem slice_origin (D : Rectangle w) (axis : Bool) (k len : ℕ) :
    (D.slice axis k len).origin = D.origin + axisPoint axis k 0 := by
  cases axis <;> simp [Rectangle.slice, axisPoint]

theorem slice_axisLength (D : Rectangle w) (axis : Bool) (k len : ℕ) :
    (D.slice axis k len).axisLength axis = len := by
  cases axis <;> simp [Rectangle.slice, Rectangle.axisLength]

theorem slice_axisLength_not (D : Rectangle w) (axis : Bool) (k len : ℕ) :
    (D.slice axis k len).axisLength (!axis) = D.axisLength (!axis) := by
  cases axis <;> simp [Rectangle.slice, Rectangle.axisLength]

theorem mem_slice_sites (D : Rectangle w) (axis : Bool) (k len : ℕ) (x : Site w w) :
    x ∈ (D.slice axis k len).sites ↔
      ∃ m < len, ∃ n < D.axisLength (!axis), x = D.origin + axisPoint axis (k+m) n := by
  rw [mem_sites_axis _ axis]
  simp only [slice_axisLength, slice_axisLength_not, slice_origin, add_assoc, axisPoint_add,
    zero_add]

theorem slice_sites_subset (D : Rectangle w) (axis : Bool) {k len : ℕ}
    (h : k+len ≤ D.axisLength axis) : (D.slice axis k len).sites ⊆ D.sites := by
  intro x hx
  obtain ⟨m, hm, n, hn, rfl⟩ := (mem_slice_sites D axis k len x).1 hx
  exact (mem_sites_axis D axis _).2 ⟨k+m, by omega, n, hn, rfl⟩

/-- The box of depth `k` about a slice that starts at `m ≥ k` is again a slice. -/
theorem normalBox_slice (D : Rectangle w) (axis : Bool) {k m : ℕ} (len : ℕ) (h : k ≤ m) :
    (D.slice axis m len).normalBox axis k = D.slice axis (m-k) (len+2*k) := by
  cases axis <;>
    simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, Rectangle.axisLength,
      Nat.cast_sub h, sub_eq_add_neg, add_assoc]

theorem card_sites_le_axis (D : Rectangle w) (axis : Bool) :
    D.sites.card ≤ D.axisLength axis * D.axisLength (!axis) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]
  cases axis <;> simp [Rectangle.axisLength, Nat.mul_comm]

end SigmaModel.GapCutFamily

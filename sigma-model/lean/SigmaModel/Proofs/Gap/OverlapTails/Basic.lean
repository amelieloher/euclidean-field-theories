module

public import SigmaModel.Statements.Gap.OverlapTrial
public import SigmaModel.Proofs.Gap.OverlapTails.Cyclic

/-!
# Sites of a rectangle in coordinates, for `GapOverlapTails` (P2:L6084–6094)

A site of a rectangle is written by its coordinate along the chosen axis and its transverse
coordinate. The graph distance splits into two cyclic distances, and the sites of a rectangle, of
a slice and of the tapered strip are described in these coordinates.
-/

public section

namespace SigmaModel.GapOverlapTails

open Gap

variable {w : ℕ}

/-- The site with coordinate `p` along the axis and transverse coordinate `y`. -/
@[expose] def raw (D : Rectangle w) (axis : Bool) (p y : ℕ) : Site w w :=
  D.origin + (if axis then ((p : ZMod w), (y : ZMod w)) else ((y : ZMod w), (p : ZMod w)))

theorem dist_raw (D : Rectangle w) (axis : Bool) (p y p' y' : ℕ) :
    siteDist (raw D axis p y) (raw D axis p' y') =
      cyc w ((p : ℤ) - p') + cyc w ((y : ℤ) - y') := by
  cases axis <;> simp [siteDist, raw, cyc, add_comm]

theorem raw_congr (D : Rectangle w) (axis : Bool) {p p' : ℕ} (h : (p : ZMod w) = p')
    (y : ℕ) : raw D axis p y = raw D axis p' y := by
  simp only [raw, h]

theorem mem_sites (D : Rectangle w) (axis : Bool) (x : Site w w) :
    x ∈ D.sites ↔
      ∃ p < D.axisLength axis, ∃ y < D.axisLength (!axis), raw D axis p y = x := by
  cases axis
  · simp only [Rectangle.sites, Rectangle.axisLength, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists, raw, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨y, p, ⟨hy, hp⟩, rfl⟩
      exact ⟨p, hp, y, hy, rfl⟩
    · rintro ⟨p, hp, y, hy, rfl⟩
      exact ⟨y, p, ⟨hy, hp⟩, rfl⟩
  · simp only [Rectangle.sites, Rectangle.axisLength, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists, raw, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨p, y, ⟨hp, hy⟩, rfl⟩
      exact ⟨p, hp, y, hy, rfl⟩
    · rintro ⟨p, hp, y, hy, rfl⟩
      exact ⟨p, y, ⟨hp, hy⟩, rfl⟩

theorem mem_slice (D : Rectangle w) (axis : Bool) (k len : ℕ) (x : Site w w) :
    x ∈ (D.slice axis k len).sites ↔
      ∃ a < len, ∃ y < D.axisLength (!axis), raw D axis (k + a) y = x := by
  have h1 : (D.slice axis k len).axisLength axis = len := by
    cases axis <;> rfl
  have h2 : (D.slice axis k len).axisLength (!axis) = D.axisLength (!axis) := by
    cases axis <;> rfl
  have h3 : ∀ a y, raw (D.slice axis k len) axis a y = raw D axis (k + a) y := by
    intro a y
    cases axis <;> ext <;> simp [raw, Rectangle.slice, add_assoc]
  rw [mem_sites _ axis, h1, h2]
  simp only [h3]

theorem slice_congr (D : Rectangle w) (axis : Bool) {k k' : ℕ} (h : (k : ZMod w) = k')
    (len : ℕ) : D.slice axis k len = D.slice axis k' len := by
  simp only [Rectangle.slice, h]

theorem mem_tapered (D : Rectangle w) (axis : Bool) (k k' B : ℕ) (u : ℕ → ℕ)
    (hu : ∀ y < D.axisLength (!axis), u y ≤ B) (x : Site w w) :
    x ∈ D.tapered axis k k' B u ↔
      ∃ o, (o = k ∨ D.axisLength axis = w ∧ o = k') ∧ ∃ y < D.axisLength (!axis), ∃ p,
        o + B ≤ p + u y ∧ p ≤ o + B + u y ∧ raw D axis p y = x := by
  have key : ∀ o, x ∈ ((Finset.range (D.axisLength (!axis))).biUnion fun y =>
      (Finset.range (2 * u y + 1)).image fun i => raw D axis (o + B - u y + i) y) ↔
      ∃ y < D.axisLength (!axis), ∃ p,
        o + B ≤ p + u y ∧ p ≤ o + B + u y ∧ raw D axis p y = x := by
    intro o
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    have := hu y hy
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨o + B - u y + i, by omega, by omega, h⟩
    · rintro ⟨p, h1, h2, h⟩
      refine ⟨p - (o + B - u y), by omega, ?_⟩
      rwa [show o + B - u y + (p - (o + B - u y)) = p by omega]
  change x ∈ (if D.axisLength axis = w then
    ((Finset.range (D.axisLength (!axis))).biUnion fun y =>
      (Finset.range (2 * u y + 1)).image fun i => raw D axis (k + B - u y + i) y) ∪
    ((Finset.range (D.axisLength (!axis))).biUnion fun y =>
      (Finset.range (2 * u y + 1)).image fun i => raw D axis (k' + B - u y + i) y)
    else (Finset.range (D.axisLength (!axis))).biUnion fun y =>
      (Finset.range (2 * u y + 1)).image fun i => raw D axis (k + B - u y + i) y) ↔ _
  split_ifs with hN
  · rw [Finset.mem_union, key, key]
    constructor
    · rintro (h | h)
      · exact ⟨k, .inl rfl, h⟩
      · exact ⟨k', .inr ⟨hN, rfl⟩, h⟩
    · rintro ⟨o, rfl | ⟨_, rfl⟩, h⟩
      · exact .inl h
      · exact .inr h
  · rw [key]
    constructor
    · exact fun h => ⟨k, .inl rfl, h⟩
    · rintro ⟨o, rfl | ⟨h, _⟩, h'⟩
      · exact h'
      · exact absurd h hN

end SigmaModel.GapOverlapTails

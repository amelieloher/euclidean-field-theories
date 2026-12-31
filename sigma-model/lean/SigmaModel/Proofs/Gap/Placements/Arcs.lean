module

public import SigmaModel.Defs.Gap.Rectangles
public import Mathlib.Algebra.Group.Nat.Range

/-!
# Slices of a rectangle as products of an arc of `ZMod w` with the other side

Used for `GapPlacements`, P2:L6155–6157. A slice of a rectangle along one axis is the image of an
arc of the circle `ZMod w` times the other side. Unions and disjointness of slices therefore follow
from the same facts on arcs.
-/

@[expose] public section

namespace SigmaModel.GapPlacements

open Gap

/-- The residues of `len` consecutive integers starting at `j`. -/
def arc (w j len : ℕ) : Finset (ZMod w) :=
  (Finset.range len).image fun x => ((j + x : ℕ) : ZMod w)

/-- The sites of `D` whose coordinate along `axis`, counted from the origin, lies in `T`. -/
def band {w : ℕ} (D : Rectangle w) (axis : Bool) (T : Finset (ZMod w)) : Finset (Site w w) :=
  (T ×ˢ Finset.range (D.axisLength (!axis))).image fun p =>
    D.origin + (if axis then (p.1, (p.2 : ZMod w)) else ((p.2 : ZMod w), p.1))

lemma arc_add (w j p q : ℕ) : arc w j (p + q) = arc w j p ∪ arc w (j + p) q := by
  unfold arc
  rw [Finset.range_add, Finset.image_union, Finset.map_eq_image, Finset.image_image]
  congr 1
  refine Finset.image_congr fun x _ => ?_
  simp [add_assoc]

lemma arc_period (w j len : ℕ) : arc w (j + w) len = arc w j len := by
  unfold arc
  refine Finset.image_congr fun x _ => ?_
  simp

lemma arc_full (w j : ℕ) [NeZero w] : arc w j w = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun a => Finset.mem_image.mpr ?_
  refine ⟨(a - (j : ZMod w)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
  rw [Nat.cast_add, ZMod.natCast_zmod_val]
  abel

/-- Two arcs which follow each other within one turn of the circle are disjoint. -/
lemma arc_disjoint {w j l j' l' : ℕ} (h : j + l ≤ j') (h' : j' + l' ≤ j + w) :
    Disjoint (arc w j l) (arc w j' l') := by
  refine Finset.disjoint_left.mpr fun a ha ha' => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp ha'
  rw [Finset.mem_range] at hx hy
  have hmod : Nat.ModEq w (j + x) (j' + y) := (ZMod.natCast_eq_natCast_iff _ _ _).mp he.symm
  have hle : j + x ≤ j' + y := by omega
  have h0 := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' hle).mp hmod) (by omega)
  omega

variable {w : ℕ} (D : Rectangle w) (axis : Bool)

lemma band_union (T U : Finset (ZMod w)) :
    band D axis (T ∪ U) = band D axis T ∪ band D axis U := by
  unfold band
  rw [Finset.union_product, Finset.image_union]

lemma band_disjoint {T U : Finset (ZMod w)} (h : Disjoint T U) :
    Disjoint (band D axis T) (band D axis U) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨p', hp', he⟩ := Finset.mem_image.mp hz'
  have h1 : p'.1 = p.1 := by
    have := add_left_cancel he
    cases axis <;> simp [Prod.ext_iff] at this
    · exact this.2
    · exact this.1
  exact Finset.disjoint_left.mp h (Finset.mem_product.mp hp).1
    (h1 ▸ (Finset.mem_product.mp hp').1)

lemma sites_slice (j len : ℕ) : (D.slice axis j len).sites = band D axis (arc w j len) := by
  ext z
  cases axis <;>
    simp only [Rectangle.slice, Rectangle.sites, band, arc, Rectangle.axisLength,
      Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  · constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨_, x, ⟨⟨y, hy, rfl⟩, hx⟩, ?_⟩
      simp [add_assoc]
    · rintro ⟨_, x, ⟨⟨y, hy, rfl⟩, hx⟩, rfl⟩
      refine ⟨x, y, ⟨hx, hy⟩, ?_⟩
      simp [add_assoc]
  · constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨_, y, ⟨⟨x, hx, rfl⟩, hy⟩, ?_⟩
      simp [add_assoc]
    · rintro ⟨_, y, ⟨⟨x, hx, rfl⟩, hy⟩, rfl⟩
      refine ⟨x, y, ⟨hx, hy⟩, ?_⟩
      simp [add_assoc]

lemma sites_eq : D.sites = band D axis (arc w 0 (D.axisLength axis)) := by
  rw [← sites_slice]
  obtain ⟨o, a, b⟩ := D
  cases axis <;> simp [Rectangle.slice, Rectangle.axisLength, Prod.mk_zero_zero]

end SigmaModel.GapPlacements

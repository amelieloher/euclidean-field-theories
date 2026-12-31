module

public import SigmaModel.Statements.Gap.StripParts

/-!
# Coordinates of strips, boxes, outer strips and pieces

Normal and tangential coordinates for the geometry of `GapStripDensity`, P2:L5851–5852. A site is
`point o axis u j`, with `u` along the normal coordinate `axis` and `j` along the other one. The
boxes and outer strips of a tangential piece have the normal range of those of the whole strip, and
the tangential range of the piece.
-/

public section

namespace SigmaModel.GapStripDensity

open Gap

variable {w : ℕ}

/-- The site at normal coordinate `s` and tangential coordinate `t` from `o`. -/
@[expose] def point (o : Site w w) (axis : Bool) (s t : ZMod w) : Site w w :=
  o + if axis then (s, t) else (t, s)

theorem point_point (o : Site w w) (axis : Bool) (a b s t : ZMod w) :
    point (point o axis a b) axis s t = point o axis (a + s) (b + t) := by
  cases axis <;> simp [point, add_assoc]

/-- Sites with normal coordinates in an interval no longer than the period, and tangential
coordinates below the period, have unique coordinates. -/
theorem point_injective_of_lt (o : Site w w) (axis : Bool) {lo u u' : ℤ} {j j' : ℕ}
    (hu : lo ≤ u ∧ u < lo + w) (hu' : lo ≤ u' ∧ u' < lo + w) (hj : j < w) (hj' : j' < w)
    (h : point o axis u j = point o axis u' j') : u = u' ∧ j = j' := by
  have h' : (u : ZMod w) = u' ∧ (j : ZMod w) = j' := by
    cases axis
    · exact (Prod.ext_iff.mp (add_left_cancel h)).symm
    · exact Prod.ext_iff.mp (add_left_cancel h)
  constructor
  · have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'.1
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega
  · have := congrArg ZMod.val h'.2
    rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hj'] at this

theorem mem_sites_iff_point (D : Rectangle w) (axis : Bool) (x : Site w w) :
    x ∈ D.sites ↔ ∃ i < D.axisLength axis, ∃ j < D.axisLength (!axis),
      x = point D.origin axis i j := by
  cases axis <;>
    simp only [Rectangle.sites, Rectangle.axisLength, point, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, ite_true, ite_false, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
  · constructor
    · rintro ⟨j, i, ⟨hj, hi⟩, rfl⟩
      exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨j, i, ⟨hj, hi⟩, rfl⟩
  · constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- A rectangle as a range of integer normal coordinates. -/
theorem mem_sites_iff_int (D : Rectangle w) (axis : Bool) (x : Site w w) :
    x ∈ D.sites ↔ ∃ u : ℤ, (0 ≤ u ∧ u < D.axisLength axis) ∧
      ∃ j < D.axisLength (!axis), x = point D.origin axis u j := by
  rw [mem_sites_iff_point D axis]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, ⟨by omega, by omega⟩, j, hj, by rw [Int.cast_natCast]⟩
  · rintro ⟨u, hu, j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    exact ⟨i, by omega, j, hj, by rw [Int.cast_natCast]⟩

/-- A slice along the normal coordinate. -/
theorem mem_slice_normal (D : Rectangle w) (axis : Bool) (k len : ℕ) (x : Site w w) :
    x ∈ (D.slice axis k len).sites ↔ ∃ i < len, ∃ j < D.axisLength (!axis),
      x = point D.origin axis (k + i) j := by
  have h₁ : (D.slice axis k len).axisLength axis = len := by cases axis <;> rfl
  have h₂ : (D.slice axis k len).axisLength (!axis) = D.axisLength (!axis) := by
    cases axis <;> rfl
  have h₃ : (D.slice axis k len).origin = point D.origin axis k 0 := by
    cases axis <;> simp [Rectangle.slice, point]
  simp only [mem_sites_iff_point _ axis, h₁, h₂, h₃, point_point, zero_add]

theorem mem_normalBox (D : Rectangle w) (axis : Bool) (k : ℕ) (x : Site w w) :
    x ∈ (D.normalBox axis k).sites ↔
      ∃ u : ℤ, (-(k : ℤ) ≤ u ∧ u < D.axisLength axis + k) ∧
        ∃ j < D.axisLength (!axis), x = point D.origin axis u j := by
  have h₁ : (D.shiftNormal axis (-(k : ℤ))).axisLength (!axis) = D.axisLength (!axis) := by
    cases axis <;> rfl
  have h₂ : (D.shiftNormal axis (-(k : ℤ))).origin =
      point D.origin axis (-(k : ℤ) : ℤ) 0 := by
    cases axis <;> simp [Rectangle.shiftNormal, point]
  rw [Rectangle.normalBox, mem_slice_normal]
  simp only [h₁, h₂, point_point, zero_add, Nat.cast_zero]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨-(k : ℤ) + i, ⟨by omega, by omega⟩, j, hj, by push_cast; rfl⟩
  · rintro ⟨u, hu, j, hj, rfl⟩
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u + k by omega)
    obtain rfl : u = -(k : ℤ) + i := by omega
    exact ⟨i, by omega, j, hj, by push_cast; rfl⟩

theorem mem_outerStrips (D : Rectangle w) (axis : Bool) (k : ℕ) (x : Site w w) :
    x ∈ D.outerStrips axis k ↔
      ∃ u : ℤ, ((-(2 * k : ℤ) ≤ u ∧ u < -(k : ℤ)) ∨
          ((D.axisLength axis : ℤ) + k ≤ u ∧ u < D.axisLength axis + 2 * k)) ∧
        ∃ j < D.axisLength (!axis), x = point D.origin axis u j := by
  have h₁ : (D.shiftNormal axis (-(2 * k : ℤ))).axisLength (!axis) = D.axisLength (!axis) := by
    cases axis <;> rfl
  have h₂ : (D.shiftNormal axis (-(2 * k : ℤ))).origin =
      point D.origin axis (-(2 * k : ℤ) : ℤ) 0 := by
    cases axis <;> simp [Rectangle.shiftNormal, point]
  rw [Rectangle.outerStrips, Finset.mem_union, mem_slice_normal, mem_slice_normal]
  simp only [h₁, h₂, point_point, zero_add, Nat.cast_zero]
  constructor
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact ⟨-(2 * k : ℤ) + i, Or.inl ⟨by omega, by omega⟩, j, hj, by push_cast; rfl⟩
    · exact ⟨D.axisLength axis + k + i, Or.inr ⟨by omega, by omega⟩, j, hj, by push_cast; rfl⟩
  · rintro ⟨u, hu | hu, j, hj, rfl⟩
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u + 2 * k by omega)
      obtain rfl : u = -(2 * k : ℤ) + i := by omega
      exact Or.inl ⟨i, by omega, j, hj, by push_cast; rfl⟩
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le
        (show 0 ≤ u - (D.axisLength axis + k) by omega)
      obtain rfl : u = D.axisLength axis + k + i := by omega
      exact Or.inr ⟨i, by omega, j, hj, by push_cast; rfl⟩

/-- The tangential coordinates of piece `p` of a strip of length `L`. -/
@[expose] def pieceRange (l a p L : ℕ) : Finset ℕ :=
  Finset.Ico (p * l - a) (min ((p + 1) * l - a) L)

theorem pieceRange_disjoint {l a p p' L : ℕ} (h : p ≠ p') :
    Disjoint (pieceRange l a p L) (pieceRange l a p' L) := by
  wlog hp : p < p' generalizing p p'
  · exact (this h.symm (by omega)).symm
  have hm : (p + 1) * l ≤ p' * l := Nat.mul_le_mul_right l hp
  rw [Finset.disjoint_left]
  intro j hj hj'
  simp only [pieceRange, Finset.mem_Ico] at hj hj'
  omega

theorem pieceRange_cover {l a m L j : ℕ} (ha : a < l) (hm : L + a ≤ m * l) :
    (∃ p : Fin m, j ∈ pieceRange l a p L) ↔ j < L := by
  constructor
  · rintro ⟨p, hp⟩
    simp only [pieceRange, Finset.mem_Ico] at hp
    omega
  · intro hj
    have hl : 0 < l := by omega
    have h₁ := Nat.div_mul_le_self (j + a) l
    have h₂ := Nat.lt_div_mul_add (a := j + a) hl
    have hp : (j + a) / l < m := (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
    refine ⟨⟨(j + a) / l, hp⟩, ?_⟩
    simp only [pieceRange, Finset.mem_Ico]
    rw [add_one_mul]
    omega

/-- The pieces have total length at most that of the strip. -/
theorem sum_card_pieceRange_le (l a m L : ℕ) :
    ∑ p : Fin m, (pieceRange l a p L).card ≤ L := by
  rw [← Finset.card_biUnion]
  · refine (Finset.card_le_card (t := Finset.range L) ?_).trans_eq (Finset.card_range L)
    intro j hj
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hj
    simp only [pieceRange, Finset.mem_Ico] at hp
    exact Finset.mem_range.mpr (by omega)
  · intro p _ p' _ h
    exact pieceRange_disjoint (Fin.val_injective.ne h)

variable (R : Rectangle w) (axis : Bool) (l a p : ℕ)

theorem piece_axisLength :
    (R.piece axis l a p).axisLength axis = R.axisLength axis := by
  cases axis <;> rfl

theorem piece_axisLength_not :
    (R.piece axis l a p).axisLength (!axis) =
      (pieceRange l a p (R.axisLength (!axis))).card := by
  rw [pieceRange, Nat.card_Ico]
  cases axis <;> rfl

theorem piece_origin :
    (R.piece axis l a p).origin = point R.origin axis 0 (p * l - a : ℕ) := by
  cases axis <;> simp [Rectangle.piece, Rectangle.slice, point]

/-- Tangential coordinates measured from the start of a piece, or from that of the strip. -/
theorem exists_piece_coordinate (u : ZMod w) (x : Site w w) :
    (∃ j < (R.piece axis l a p).axisLength (!axis),
        x = point (R.piece axis l a p).origin axis u j) ↔
      ∃ j ∈ pieceRange l a p (R.axisLength (!axis)), x = point R.origin axis u j := by
  simp only [piece_axisLength_not, piece_origin, point_point, zero_add, ← Nat.cast_add]
  simp only [pieceRange, Nat.card_Ico, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨p * l - a + j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j - (p * l - a), by omega, ?_⟩
    rw [Nat.add_sub_cancel' hj.1]

theorem mem_piece (x : Site w w) :
    x ∈ (R.piece axis l a p).sites ↔
      ∃ u : ℤ, (0 ≤ u ∧ u < R.axisLength axis) ∧
        ∃ j ∈ pieceRange l a p (R.axisLength (!axis)), x = point R.origin axis u j := by
  simp only [mem_sites_iff_int _ axis, exists_piece_coordinate, piece_axisLength]

theorem mem_piece_normalBox (k : ℕ) (x : Site w w) :
    x ∈ ((R.piece axis l a p).normalBox axis k).sites ↔
      ∃ u : ℤ, (-(k : ℤ) ≤ u ∧ u < R.axisLength axis + k) ∧
        ∃ j ∈ pieceRange l a p (R.axisLength (!axis)), x = point R.origin axis u j := by
  simp only [mem_normalBox, exists_piece_coordinate, piece_axisLength]

theorem mem_piece_outerStrips (k : ℕ) (x : Site w w) :
    x ∈ (R.piece axis l a p).outerStrips axis k ↔
      ∃ u : ℤ, ((-(2 * k : ℤ) ≤ u ∧ u < -(k : ℤ)) ∨
          ((R.axisLength axis : ℤ) + k ≤ u ∧ u < R.axisLength axis + 2 * k)) ∧
        ∃ j ∈ pieceRange l a p (R.axisLength (!axis)), x = point R.origin axis u j := by
  simp only [mem_outerStrips, exists_piece_coordinate, piece_axisLength]

end SigmaModel.GapStripDensity

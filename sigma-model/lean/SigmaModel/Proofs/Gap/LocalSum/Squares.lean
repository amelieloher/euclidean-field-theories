module

public import SigmaModel.Defs.Compact.Grid

/-!
# Squares through a site, for `GapLocalSum` (P2:L5879–5884)

A square of side `h` through `x` lies in the ball of radius `h` about `x`, and `x` sits at depth
at least `u` in `(h - 2u)²` squares of side `h`, when `h` does not exceed the period.
-/

public section

namespace SigmaModel.GapLocalSum

variable {R : ℕ}

/-- A square of side `h` which contains `x` lies in the ball of radius `h` about `x`. -/
theorem square_subset_ball {o x : Site R R} {h : ℕ} (hx : x ∈ square o h) :
    square o h ⊆ Compact.ball x h := by
  intro y hy
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hx hy
  obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := hx
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hy
  simp only [Compact.ball, square, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  refine ⟨i + h - a, j + h - b, ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.cast_sub (by omega : a ≤ i + h), Nat.cast_sub (by omega : b ≤ j + h)]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Nat.cast_add] <;>
    ring

/-- A square contains its corner. -/
theorem corner_mem_square (o : Site R R) {h : ℕ} (hh : 1 ≤ h) : o ∈ square o h := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨0, 0, ⟨hh, hh⟩, by simp⟩

/-- A coordinate within `u` of `c` lies in the window which starts `a ≥ u` before `c`. -/
private theorem coordinate_offset {c d : ZMod R} {a u h : ℕ}
    (hd : (d - c).valMinAbs.natAbs ≤ u) (ha : u ≤ a) (ha' : a + u < h) :
    ∃ k < h, c - (a : ZMod R) + (k : ZMod R) = d := by
  set e := (d - c).valMinAbs with he
  have hcast : (e : ZMod R) = d - c := ZMod.coe_valMinAbs _
  refine ⟨((a : ℤ) + e).toNat, by omega, ?_⟩
  have hk : ((((a : ℤ) + e).toNat : ℕ) : ℤ) = (a : ℤ) + e := Int.toNat_of_nonneg (by omega)
  have hk' : ((((a : ℤ) + e).toNat : ℕ) : ZMod R) = (a : ZMod R) + (e : ZMod R) := by
    have := congrArg (fun z : ℤ => (z : ZMod R)) hk
    simpa only [Int.cast_natCast, Int.cast_add] using this
  rw [hk', hcast]
  ring

/-- At depth at least `u` in a square, the whole `u`-neighbourhood lies in the square. -/
theorem neighbourhood_subset_square [NeZero R] {x : Site R R} {a b u h : ℕ}
    (ha : u ≤ a) (ha' : a + u < h) (hb : u ≤ b) (hb' : b + u < h) :
    Compact.neighbourhood {x} u ⊆ square (x - ((a : ZMod R), (b : ZMod R))) h := by
  intro z hz
  simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left, siteDist] at hz
  obtain ⟨k, hk, hk'⟩ := coordinate_offset (c := x.1) (d := z.1) (a := a) (u := u) (h := h)
    (by omega) ha ha'
  obtain ⟨l, hl, hl'⟩ := coordinate_offset (c := x.2) (d := z.2) (a := b) (u := u) (h := h)
    (by omega) hb hb'
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨k, l, ⟨hk, hl⟩, Prod.ext hk' hl'⟩

/-- There are `(h - 2u)²` squares of side `h` which hold `x` together with its
`u`-neighbourhood. -/
theorem exists_deep_corners [NeZero R] (x : Site R R) {u h : ℕ} (hu : 2 * u < h) (hR : h ≤ R) :
    ∃ G : Finset (Site R R), G.card = (h - 2 * u) ^ 2 ∧
      ∀ o ∈ G, x ∈ square o h ∧ Compact.neighbourhood {x} u ⊆ square o h := by
  set I := Finset.Ico u (h - u) with hI
  refine ⟨(I ×ˢ I).image fun k => x - ((k.1 : ZMod R), (k.2 : ZMod R)), ?_, ?_⟩
  · have hinj : ∀ a ∈ I, ∀ b ∈ I, (a : ZMod R) = (b : ZMod R) → a = b := by
      intro a ha b hb hab
      rw [hI, Finset.mem_Ico] at ha hb
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
    rw [Finset.card_image_of_injOn, Finset.card_product, hI, Nat.card_Ico, sq]
    · congr 1 <;> omega
    · intro p hp q hq hpq
      rw [Finset.coe_product, Set.mem_prod] at hp hq
      have h' := sub_right_injective hpq
      rw [Prod.mk.injEq] at h'
      exact Prod.ext (hinj _ hp.1 _ hq.1 h'.1) (hinj _ hp.2 _ hq.2 h'.2)
  · intro o ho
    rw [Finset.mem_image] at ho
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := ho
    rw [Finset.mem_product, hI, Finset.mem_Ico, Finset.mem_Ico] at hab
    refine ⟨?_, neighbourhood_subset_square hab.1.1 (by omega) hab.2.1 (by omega)⟩
    simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    exact ⟨a, b, ⟨by omega, by omega⟩, sub_add_cancel _ _⟩

end SigmaModel.GapLocalSum

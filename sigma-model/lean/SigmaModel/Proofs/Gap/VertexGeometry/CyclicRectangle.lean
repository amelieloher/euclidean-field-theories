module

public import SigmaModel.Defs.Gap.Vertex
public import SigmaModel.Proofs.Moves.FineMatch.Squares

/-!
# Graph interiors of cyclic rectangles

An interval with an exterior site on a cyclic axis has two endpoints. In a product of
two such intervals, the graph boundary is the union of the four endpoint sides.
Used for GapVertexGeometry and GapOutputInterior, P2:L6187.
-/

public section

namespace SigmaModel.GapVertexGeometry

/-- The closed interval starting at `a` and extending `l` steps in the positive direction. -/
def cyclicInterval {R : ℕ} (a : ZMod R) (l : ℕ) : Finset (ZMod R) :=
  (Finset.range (l + 1)).image fun j : ℕ => a + (j : ZMod R)

theorem mem_cyclicInterval {R : ℕ} {a x : ZMod R} {l : ℕ} :
    x ∈ cyclicInterval a l ↔ ∃ i ≤ l, a + (i : ZMod R) = x := by
  simp [cyclicInterval]

theorem cyclicInterval_card_le {R : ℕ} (a : ZMod R) (l : ℕ) :
    (cyclicInterval a l).card ≤ l + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)

theorem mem_cyclicInterval_iff_val {R : ℕ} [NeZero R] {a x : ZMod R} {l : ℕ} (hl : l < R) :
    x ∈ cyclicInterval a l ↔ (x - a).val ≤ l := by
  rw [mem_cyclicInterval]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (hi.trans_lt hl)]
    exact hi
  · intro hx
    exact ⟨_, hx, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩

private theorem endpoint_outside {R : ℕ} [NeZero R] (a : ZMod R) {l : ℕ} (hl : l + 2 ≤ R) :
    a - 1 ∉ cyclicInterval a l ∧ a + (l : ZMod R) + 1 ∉ cyclicInterval a l := by
  have hR : 1 ≤ R := by omega
  have h₁ : (-1 : ZMod R) = ((R - 1 : ℕ) : ZMod R) := by
    rw [Nat.cast_sub hR, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [mem_cyclicInterval_iff_val (by omega), mem_cyclicInterval_iff_val (by omega)]
  rw [sub_right_comm a 1 a, sub_self, zero_sub, h₁, ZMod.val_natCast_of_lt (by omega)]
  rw [add_right_comm a (l : ZMod R) 1, add_assoc, add_sub_cancel_left]
  have he : (1 : ZMod R) + (l : ZMod R) = ((1 + l : ℕ) : ZMod R) := by simp
  rw [he, ZMod.val_natCast_of_lt (by omega)]
  omega

private theorem inner_neighbours {R : ℕ} [NeZero R] {a x : ZMod R} {l : ℕ}
    (hlo : 0 < (x - a).val) (hhi : (x - a).val < l) :
    x - 1 ∈ cyclicInterval a l ∧ x + 1 ∈ cyclicInterval a l := by
  set i := (x - a).val
  have hx : a + (i : ZMod R) = x := by simp [i]
  rw [← hx]
  refine ⟨mem_cyclicInterval.2 ⟨i - 1, by omega, ?_⟩,
    mem_cyclicInterval.2 ⟨i + 1, by omega, ?_⟩⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, add_sub_assoc]
  · rw [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem one_step {R : ℕ} [NeZero R] {x y : Site R R} (h : siteDist y x = 1) :
    y = x + (1, 0) ∨ y = x + (-1, 0) ∨ y = x + (0, 1) ∨ y = x + (0, -1) := by
  obtain ⟨⟨i,j⟩, hv, -, -, hy⟩ := FineMatch.exists_offs y x
  have h' : i.natAbs + j.natAbs = 1 := hv.trans h
  have hc : (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
      (i = 0 ∧ j = -1) := by omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [FineMatch.offs, hy]

private theorem siteDist_symm {R : ℕ} (x y : Site R R) : siteDist x y = siteDist y x := by
  simp only [siteDist, ← ZMod.natAbs_valMinAbs_neg (x.1 - y.1),
    ← ZMod.natAbs_valMinAbs_neg (x.2 - y.2), neg_sub]

/-- The graph interior is the product of the two open intervals in translated coordinates. -/
theorem mem_cyclicRectangle_interior {R : ℕ} [NeZero R] {a b : ZMod R} {l m : ℕ}
    (hl : l + 2 ≤ R) (hm : m + 2 ≤ R) {x : Site R R} :
    let S := cyclicInterval a l ×ˢ cyclicInterval b m
    x ∈ S \ Gap.boundary S ↔
      (0 < (x.1 - a).val ∧ (x.1 - a).val < l) ∧
        (0 < (x.2 - b).val ∧ (x.2 - b).val < m) := by
  classical
  let A := cyclicInterval a l
  let B := cyclicInterval b m
  change x ∈ A ×ˢ B \ Gap.boundary (A ×ˢ B) ↔ _
  simp only [Finset.mem_sdiff, Gap.boundary, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨ha,hb⟩, hn⟩
    have ha' := (mem_cyclicInterval_iff_val (by omega : l < R)).1 ha
    have hb' := (mem_cyclicInterval_iff_val (by omega : m < R)).1 hb
    have hr : 2 ≤ R := by omega
    have dis (v : ℤ × ℤ) (h : v.1.natAbs + v.2.natAbs = 1) :
        siteDist x (x + FineMatch.offs R v) = 1 := by
      rw [siteDist_symm, FineMatch.siteDist_add_offs _ _ (by omega) (by omega), h]
    have ea := endpoint_outside a hl
    have eb := endpoint_outside b hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra! h
    · have he : x.1 = a := sub_eq_zero.mp (by
        rw [← ZMod.val_eq_zero]; omega)
      apply hn
      refine ⟨⟨ha,hb⟩, x + FineMatch.offs R (-1, 0), ?_, dis _ rfl⟩
      simpa [FineMatch.offs, he, sub_eq_add_neg, hb, A, B] using ea.1
    · have he : x.1 = a + (l : ZMod R) :=
        eq_add_of_sub_eq' (by rw [← ZMod.natCast_zmod_val (x.1 - a), show (x.1-a).val = l by omega])
      apply hn
      refine ⟨⟨ha,hb⟩, x + FineMatch.offs R (1, 0), ?_, dis _ rfl⟩
      simpa [FineMatch.offs, he, hb, A, B] using ea.2
    · have he : x.2 = b := sub_eq_zero.mp (by
        rw [← ZMod.val_eq_zero]; omega)
      apply hn
      refine ⟨⟨ha,hb⟩, x + FineMatch.offs R (0, -1), ?_, dis _ rfl⟩
      simpa [FineMatch.offs, he, sub_eq_add_neg, ha] using eb.1
    · have he : x.2 = b + (m : ZMod R) :=
        eq_add_of_sub_eq' (by rw [← ZMod.natCast_zmod_val (x.2 - b), show (x.2-b).val = m by omega])
      apply hn
      refine ⟨⟨ha,hb⟩, x + FineMatch.offs R (0, 1), ?_, dis _ rfl⟩
      simpa [FineMatch.offs, he, ha] using eb.2
  · rintro ⟨⟨hlo,hhi⟩, ⟨hlo',hhi'⟩⟩
    have ha := (mem_cyclicInterval_iff_val (by omega : l < R)).2 hhi.le
    have hb := (mem_cyclicInterval_iff_val (by omega : m < R)).2 hhi'.le
    have ea := inner_neighbours hlo hhi
    have eb := inner_neighbours hlo' hhi'
    refine ⟨⟨ha,hb⟩, ?_⟩
    rintro ⟨-, y, hy, hd⟩
    rw [siteDist_symm] at hd
    rcases one_step hd with rfl | rfl | rfl | rfl
    · exact hy ⟨ea.2, by simpa using hb⟩
    · exact hy ⟨by change x.1 + -1 ∈ A; rw [← sub_eq_add_neg]; exact ea.1, by simpa using hb⟩
    · exact hy ⟨by simpa using ha, eb.2⟩
    · refine hy ⟨by simpa using ha, ?_⟩
      change x.2 + -1 ∈ B
      rw [← sub_eq_add_neg]
      exact eb.1

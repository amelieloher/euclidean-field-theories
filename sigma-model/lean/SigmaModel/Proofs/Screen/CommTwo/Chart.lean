module

public import SigmaModel.Statements.Screen.Retained
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Chart lemmas for retained tiles and separated products, L5827 and L6034.
Adapted from an earlier retained-box proof in sigma-model,
itself adapted from Proofs/Cluster/Geometry/Retained.lean. -/

public section

namespace SigmaModel.ScreenCommTwo

private theorem chart_val {t m : ℕ} {side : ℕ}
    (ht : t = 0 ∨ max 3 (side + 2) ≤ t) (hm : m < side)
    (a : ZMod t) : (a + (m : ZMod t) - a).val = m := by
  rw [add_sub_cancel_left]
  rcases ht with rfl | h
  · exact Int.natAbs_natCast m
  · exact ZMod.val_natCast_of_lt (by omega)

/-- Coordinates of the members of a square. -/
theorem mem_sq {t w side : ℕ} {a x : Site t w} :
    x ∈ square a side ↔ ∃ i < side, ∃ j < side, x = a + ((i : ZMod t), (j : ZMod w)) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩
    exact ⟨i, hi, j, hj, by rw [← h]⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨i, j, ⟨hi, hj⟩, by rw [h]⟩

theorem boxTile_at {t w side : ℕ} (hb : IsScreenBox t w side) (a : Site t w) {i j : ℕ}
    (hi : i < side) (hj : j < side) (ℓ : ℕ) :
    costCell a ℓ (a + ((i : ZMod t), (j : ZMod w))) =
      square (a + (((i / ℓ * ℓ : ℕ) : ZMod t), ((j / ℓ * ℓ : ℕ) : ZMod w))) ℓ := by
  have h1 := chart_val hb.2.1 hi a.1
  have h2 := chart_val hb.2.2 hj a.2
  simp only [costCell, Prod.fst_add, Prod.snd_add, h1, h2]

/-- Members of a tile are the points with the same quotients. -/
theorem mem_boxTile {t w side : ℕ} (hb : IsScreenBox t w side) (a : Site t w) {i j ℓ : ℕ}
    (hl : 0 < ℓ) (hi : i < side) (hj : j < side) {y : Site t w} :
    y ∈ costCell a ℓ (a + ((i : ZMod t), (j : ZMod w))) ↔
      ∃ i' j', i' / ℓ = i / ℓ ∧ j' / ℓ = j / ℓ ∧ y = a + ((i' : ZMod t), (j' : ZMod w)) := by
  rw [boxTile_at hb a hi hj, mem_sq]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    refine ⟨i / ℓ * ℓ + p, j / ℓ * ℓ + q, ?_, ?_, ?_⟩
    · rw [mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hp, add_zero]
    · rw [mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hq, add_zero]
    · rw [add_assoc]; push_cast; rfl
  · rintro ⟨i', j', h1, h2, rfl⟩
    refine ⟨i' % ℓ, Nat.mod_lt _ hl, j' % ℓ, Nat.mod_lt _ hl, ?_⟩
    rw [← h1, ← h2, add_assoc]
    congr 1
    refine Prod.ext ?_ ?_
    · change ((i' : ℕ) : ZMod t) = ((i' / ℓ * ℓ : ℕ) : ZMod t) + ((i' % ℓ : ℕ) : ZMod t)
      rw [← Nat.cast_add, Nat.div_add_mod']
    · change ((j' : ℕ) : ZMod w) = ((j' / ℓ * ℓ : ℕ) : ZMod w) + ((j' % ℓ : ℕ) : ZMod w)
      rw [← Nat.cast_add, Nat.div_add_mod']

theorem quot_lt {side ℓ i i' : ℕ} (hl : 0 < ℓ) (hd : ℓ ∣ side) (hi : i < side)
    (h : i' / ℓ = i / ℓ) : i' < side := by
  obtain ⟨c, rfl⟩ := hd
  rw [mul_comm] at hi ⊢
  exact (Nat.div_lt_iff_lt_mul hl).mp (h ▸ (Nat.div_lt_iff_lt_mul hl).mpr hi)

theorem tile_mem_self {t w side : ℕ} (hb : IsScreenBox t w side) {a x : Site t w} {ℓ : ℕ}
    (hl : 0 < ℓ) (hx : x ∈ square a side) : x ∈ costCell a ℓ x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  exact (mem_boxTile hb a hl hi hj).mpr ⟨i, j, rfl, rfl, rfl⟩

theorem tile_sub {t w side : ℕ} (hb : IsScreenBox t w side) {a x : Site t w} {ℓ : ℕ}
    (hl : 0 < ℓ) (hd : ℓ ∣ side) (hx : x ∈ square a side) :
    costCell a ℓ x ⊆ square a side := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  intro y hy
  obtain ⟨i', j', h1, h2, rfl⟩ := (mem_boxTile hb a hl hi hj).mp hy
  exact mem_sq.mpr ⟨i', quot_lt hl hd hi h1, j', quot_lt hl hd hj h2, rfl⟩

theorem tile_eq_at_member {t w side ℓ m : ℕ} (hb : IsScreenBox t w side)
    {a x y : Site t w} (hl : 0 < ℓ) (hd : ℓ ∣ side) (hlm : ℓ ∣ m)
    (hx : x ∈ square a side) (hy : y ∈ costCell a ℓ x) :
    costCell a m y = costCell a m x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  obtain ⟨i', j', h1, h2, rfl⟩ := (mem_boxTile hb a hl hi hj).mp hy
  obtain ⟨c, rfl⟩ := hlm
  rw [boxTile_at hb a hi hj, boxTile_at hb a (quot_lt hl hd hi h1) (quot_lt hl hd hj h2)]
  rw [← Nat.div_div_eq_div_mul i', ← Nat.div_div_eq_div_mul j', h1, h2,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

theorem tile_one {t w side : ℕ} (hb : IsScreenBox t w side) {a x : Site t w}
    (hx : x ∈ square a side) : costCell a 1 x = {x} := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  ext y
  rw [mem_boxTile hb a Nat.one_pos hi hj, Finset.mem_singleton]
  simp only [Nat.div_one]
  constructor
  · rintro ⟨i', j', rfl, rfl, h⟩; exact h
  · rintro rfl; exact ⟨i, j, rfl, rfl, rfl⟩

theorem tile_dist {t w side : ℕ} (hb : IsScreenBox t w side) {a x y : Site t w} {ℓ : ℕ}
    (hl : 0 < ℓ) (hx : x ∈ square a side) (hy : y ∈ costCell a ℓ x) :
    siteDist x y ≤ 2 * ℓ := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  obtain ⟨i', j', h1, h2, rfl⟩ := (mem_boxTile hb a hl hi hj).mp hy
  refine ((Bg.TorusPaths.proof t w _ _).2.2.2.2.2.2.2.1
    ![(i' : ℤ) - i, (j' : ℤ) - j] ?_).trans ?_
  · refine Prod.ext ?_ ?_
    · change (((i' : ℤ) - i : ℤ) : ZMod t) = a.1 + (i' : ZMod t) - (a.1 + (i : ZMod t))
      push_cast; ring
    · change (((j' : ℤ) - j : ℤ) : ZMod w) = a.2 + (j' : ZMod w) - (a.2 + (j : ZMod w))
      push_cast; ring
  · have e1 := Nat.div_add_mod i ℓ
    have e2 := Nat.div_add_mod i' ℓ
    have e3 := Nat.div_add_mod j ℓ
    have e4 := Nat.div_add_mod j' ℓ
    have b1 := Nat.mod_lt i hl
    have b2 := Nat.mod_lt i' hl
    have b3 := Nat.mod_lt j hl
    have b4 := Nat.mod_lt j' hl
    rw [h1] at e2
    rw [h2] at e4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

end SigmaModel.ScreenCommTwo

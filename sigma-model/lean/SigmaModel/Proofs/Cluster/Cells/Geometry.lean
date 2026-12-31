module

public import SigmaModel.Statements.Cluster.Grid
public import Mathlib.Tactic.FinCases

/-!
# Cell geometry for the reversal
The assigned interior and the offsets of its boundary neighbours used at L6177.
-/

public section

namespace SigmaModel.ScreenCells

/-- Fine torus site at the given offsets from a coarse vertex. -/
def cellPoint {a b t w : ℕ} (o : Site t w) (S : ℕ) (v : Site a b) (i j : ℕ) : Site t w :=
  screenVertex o S v + ((i : ZMod t), (j : ZMod w))

private theorem interior_offsets {a b t w S : ℕ} (o : Site t w) {v : Site a b} {x : Site t w}
    (hx : x ∈ screenCellInterior o S v) :
    ∃ i j : ℕ, 0 < i ∧ i < S ∧ 0 < j ∧ j < S ∧ x = cellPoint o S v i j := by
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  refine ⟨i + 1, j + 1, by omega, by omega, by omega, by omega, ?_⟩
  apply Prod.ext <;> simp [cellPoint] <;> abel

private theorem fineCoord {a S : ℕ} [NeZero a] [NeZero (a * S)] (hS : 0 < S)
    (v : ZMod a) (k : ℕ) (hk : k ≤ S) :
    let u := ((S * v.val + k : ℕ) : ZMod (a * S)).val
    ((u / S : ℕ) : ZMod a) = v + (if k = S then 1 else 0) ∧
      u % S = if k = S then 0 else k := by
  have repr (z : ZMod a) (r : ℕ) (hr : r < S) :
      ((S * z.val + r : ℕ) : ZMod (a * S)).val = S * z.val + r := by
    have hz := Nat.mul_le_mul_left S (Nat.succ_le_of_lt (ZMod.val_lt z))
    rw [Nat.mul_succ, Nat.mul_comm S a] at hz
    exact ZMod.val_natCast_of_lt (by omega)
  dsimp only
  by_cases he : k = S
  · subst k
    have hs : ((S * v.val + S : ℕ) : ZMod (a * S)) =
        ((S * (v + 1).val + 0 : ℕ) : ZMod (a * S)) := by
      rw [Nat.add_zero, ← Nat.mul_succ,
        ← ZMod.natCast_mod (S * (v.val + 1)) (a * S),
        Nat.mul_comm a S, Nat.mul_mod_mul_left]
      rw [show (v + 1).val = (v.val + 1) % a by
        rw [← ZMod.val_natCast]; simp]
    rw [hs, repr (v + 1) 0 hS, Nat.mul_add_div hS, Nat.mul_add_mod]
    simp
  · have hr : k < S := lt_of_le_of_ne hk he
    rw [repr v k hr, Nat.mul_add_div hS, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt hr]
    simp [he]

/-- Quotient and remainder coordinates at offsets in the closed cell, including wraparound. -/
theorem cellPoint_coords {a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hS : 0 < S)
    (o : Site (a * S) (b * S)) (v : Site a b) {i j : ℕ} (hi : i ≤ S) (hj : j ≤ S) :
    let x := cellPoint o S v i j
    screenOwner a b o S x = v + ((if i = S then 1 else 0), (if j = S then 1 else 0)) ∧
      (x.1 - o.1).val % S = (if i = S then 0 else i) ∧
      (x.2 - o.2).val % S = (if j = S then 0 else j) := by
  have hx : (cellPoint o S v i j).1 - o.1 = ((S * v.1.val + i : ℕ) : ZMod (a * S)) := by
    simp [cellPoint, screenVertex]
    abel
  have hy : (cellPoint o S v i j).2 - o.2 = ((S * v.2.val + j : ℕ) : ZMod (b * S)) := by
    simp [cellPoint, screenVertex]
    abel
  obtain ⟨hq, hr⟩ := fineCoord hS v.1 i hi
  obtain ⟨hq', hr'⟩ := fineCoord hS v.2 j hj
  dsimp only [screenOwner]
  rw [hx, hy]
  exact ⟨Prod.ext hq hq', hr, hr'⟩

/-- An interior point is assigned to its own coarse cell. -/
theorem owner_of_mem {a b t w S : ℕ} [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (ht : ScreeningTorus a b S t w) {o : Site t w} {v : Site a b} {x : Site t w}
    (hx : x ∈ screenCellInterior o S v) : screenOwner a b o S x = v := by
  obtain ⟨hS, _, _, rfl, rfl⟩ := ht
  obtain ⟨i, j, _, hi, _, hj, rfl⟩ := interior_offsets o hx
  have hc := (cellPoint_coords hS o v hi.le hj.le).1
  simpa only [ite_eq_right hi.ne, ite_eq_right hj.ne,
    show ((0, 0) : Site a b) = 0 from rfl, add_zero] using hc

/-- Exterior neighbours lie in the closed cell, including across a periodic seam. -/
theorem neighbour_offsets {a b t w S : ℕ} {o : Site t w} {v : Site a b} {y : Site t w}
    (hy : y ∈ Bg.exteriorNeighbours (screenCellInterior o S v)) :
    ∃ i j : ℕ, i ≤ S ∧ j ≤ S ∧ y = cellPoint o S v i j := by
  obtain ⟨_, x, hx, k, h | h⟩ := hy
  · obtain ⟨i, j, _, hi, _, hj, rfl⟩ := interior_offsets o hx
    fin_cases k
    · refine ⟨i + 1, j, by omega, hj.le, h.trans ?_⟩
      simp [cellPoint, step, add_assoc]
    · refine ⟨i, j + 1, hi.le, by omega, h.trans ?_⟩
      simp [cellPoint, step, add_assoc]
  · obtain ⟨i, j, hi, hi', hj, hj', rfl⟩ := interior_offsets o hx
    have he := eq_sub_of_add_eq h.symm
    fin_cases k
    · refine ⟨i - 1, j, by omega, hj'.le, he.trans ?_⟩
      apply Prod.ext <;> simp [cellPoint, step, Nat.cast_sub (show 1 ≤ i by omega), sub_eq_add_neg,
        add_assoc]
    · refine ⟨i, j - 1, hi'.le, by omega, he.trans ?_⟩
      apply Prod.ext <;> simp [cellPoint, step, Nat.cast_sub (show 1 ≤ j by omega), sub_eq_add_neg,
        add_assoc]

end SigmaModel.ScreenCells

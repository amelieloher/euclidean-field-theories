module

public import SigmaModel.Statements.Cost.TraceGeometry
import SigmaModel.Proofs.Model.Literal.SquareGeometry
import Mathlib.Tactic.Linarith

/-!
# Trace strip

`CostTraceStrip.Stmt` (L5115) uses the translated square chart. The cell argument
is adapted from an earlier proof.


-/

public section

namespace SigmaModel

private theorem memSquareChart {R s : ℕ} {a x : Site R R} :
    x ∈ square a s ↔ ∃ i < s, ∃ j < s, x = a + ((i : ZMod R), (j : ZMod R)) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem chartAdd {R : ℕ} (a : Site R R) (h i j : ℕ) :
    a + ((h : ZMod R), (h : ZMod R)) + ((i : ZMod R), (j : ZMod R)) =
      a + (((h + i : ℕ) : ZMod R), ((h + j : ℕ) : ZMod R)) :=
  Prod.ext (by simp [add_assoc]) (by simp [add_assoc])

private theorem memGridCell {R u v : ℕ} [NeZero R] (a : Site R R)
    (hu : u ≤ R) (hv : 0 < v) (hvu : v ∣ u) (hvR : v ∣ R)
    {i j : ℕ} (hi : i < u) (hj : j < u) {y : Site R R} :
    y ∈ costCellOf a v (a + ((i : ZMod R), (j : ZMod R))) ↔
      ∃ i' < u, ∃ j' < u, i' / v = i / v ∧ j' / v = j / v ∧
        y = a + ((i' : ZMod R), (j' : ZMod R)) := by
  have hval {k : ℕ} (hk : k < u) : ((k : ZMod R)).val = k :=
    ZMod.val_natCast_of_lt (hk.trans_le hu)
  have howner {k : ℕ} (hk : k < u) : ((k / v : ℕ) : ZMod (R / v)).val = k / v :=
    ZMod.val_natCast_of_lt (Nat.div_lt_div_of_lt_of_dvd hvR (hk.trans_le hu))
  have hoffset {k r : ℕ} (hk : k < u) (hr : r < v) : v * (k / v) + r < u := by
    obtain ⟨c, rfl⟩ := hvu
    calc
      v * (k / v) + r < v * (k / v) + v := Nat.add_lt_add_left hr _
      _ = v * (k / v + 1) := (Nat.mul_succ ..).symm
      _ ≤ v * c := Nat.mul_le_mul_left _ (Nat.div_lt_of_lt_mul hk)
  unfold costCellOf screenVertex screenOwner
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, hval hi, hval hj,
    howner hi, howner hj, memSquareChart]
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    refine ⟨v * (i / v) + r, hoffset hi hr, v * (j / v) + s, hoffset hj hs, ?_, ?_, ?_⟩
    · rw [Nat.mul_add_div hv, Nat.div_eq_of_lt hr, add_zero]
    · rw [Nat.mul_add_div hv, Nat.div_eq_of_lt hs, add_zero]
    · rw [add_assoc]
      push_cast
      rfl
  · rintro ⟨i', _, j', _, hi', hj', rfl⟩
    refine ⟨i' % v, Nat.mod_lt _ hv, j' % v, Nat.mod_lt _ hv, ?_⟩
    rw [← hi', ← hj', add_assoc]
    have hadd :
        ((↑(v * (i' / v)) : ZMod R), (↑(v * (j' / v)) : ZMod R)) +
          ((↑(i' % v) : ZMod R), (↑(j' % v) : ZMod R)) =
          ((i' : ZMod R), (j' : ZMod R)) := by
      simp only [Prod.mk_add_mk, ← Nat.cast_add, Nat.div_add_mod]
    rw [hadd]

private theorem coordinateInStrip {u v w i i' : ℕ} (hv : 0 < v) (hvu : v ∣ u)
    (hi : w * v ≤ i) (hi' : i < u - w * v) (he : i' / v = i / v) :
    w * v ≤ i' ∧ i' < u - w * v := by
  obtain ⟨c, rfl⟩ := hvu
  have hlo := (Nat.le_div_iff_mul_le hv).mpr hi
  have hright : v * c - w * v = v * (c - w) := by rw [Nat.mul_sub, Nat.mul_comm v w]
  rw [hright] at hi' ⊢
  have hhi : i / v < c - w := Nat.div_lt_of_lt_mul hi'
  refine ⟨(Nat.le_div_iff_mul_le hv).mp (he ▸ hlo), ?_⟩
  exact (Nat.div_lt_iff_lt_mul hv).mp (by rwa [he]) |>.trans_eq (Nat.mul_comm _ _)

private theorem squareStripCount (u h : ℕ) : u ^ 2 - (u - 2 * h) ^ 2 ≤ 4 * h * u := by
  by_cases hh : 2 * h ≤ u
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [Nat.add_sub_cancel_left, Nat.sub_le_iff_le_add]
    nlinarith
  · refine (Nat.sub_le _ _).trans ?_
    rw [sq]
    exact Nat.mul_le_mul_right u (by omega)

theorem CostTraceStrip.proof : CostTraceStrip.Stmt := by
  intro R u v w _ _ hv hvu huR a Q h S
  have hu : u ≤ R := Nat.le_of_dvd (NeZero.pos R) huR
  have hvR : v ∣ R := hvu.trans huR
  have inS {i j : ℕ} (hi : h ≤ i) (hi' : i < u - h) (hj : h ≤ j) (hj' : j < u - h) :
      a + ((i : ZMod R), (j : ZMod R)) ∈ S := by
    refine memSquareChart.mpr ⟨i - h, by omega, j - h, by omega, ?_⟩
    rw [chartAdd, Nat.add_sub_cancel' hi, Nat.add_sub_cancel' hj]
  have ofS {x : Site R R} (hx : x ∈ S) :
      ∃ i j : ℕ, h ≤ i ∧ i < u - h ∧ h ≤ j ∧ j < u - h ∧
        x = a + ((i : ZMod R), (j : ZMod R)) := by
    obtain ⟨i, hi, j, hj, rfl⟩ := memSquareChart.mp hx
    exact ⟨h + i, h + j, by omega, by omega, by omega, by omega, chartAdd ..⟩
  have hSQ : S ⊆ Q := by
    intro x hx
    obtain ⟨i, j, _, hi, _, hj, rfl⟩ := ofS hx
    exact memSquareChart.mpr ⟨i, by omega, j, by omega, rfl⟩
  have hcell : ∀ x ∈ S, costCellOf a v x ⊆ S := by
    intro x hx y hy
    obtain ⟨i, j, hlo, hhi, klo, khi, rfl⟩ := ofS hx
    obtain ⟨i', _, j', _, he, ke, rfl⟩ :=
      (memGridCell a hu hv hvu hvR (show i < u by omega) (show j < u by omega)).mp hy
    obtain ⟨hi', hi''⟩ := coordinateInStrip hv hvu hlo hhi he
    obtain ⟨hj', hj''⟩ := coordinateInStrip hv hvu klo khi ke
    exact inS hi' hi'' hj' hj''
  refine ⟨hSQ, hcell, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨hxQ, hxS⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i, hi, j, hj, rfl⟩ := memSquareChart.mp hxQ
    obtain ⟨i', hi', j', hj', he, ke, rfl⟩ := (memGridCell a hu hv hvu hvR hi hj).mp hy
    refine Finset.mem_sdiff.mpr ⟨memSquareChart.mpr ⟨i', hi', j', hj', rfl⟩, fun hyS => ?_⟩
    exact hxS (hcell _ hyS ((memGridCell a hu hv hvu hvR hi' hj').mpr
      ⟨i, hi, j, hj, he.symm, ke.symm, rfl⟩))
  · have hQcard : Q.card = u ^ 2 := (SquareGeometry.proof R u a hu).1
    have hScard : S.card = (u - 2 * h) ^ 2 :=
      (SquareGeometry.proof R (u - 2 * h) (a + ((h : ZMod R), (h : ZMod R)))
        ((Nat.sub_le _ _).trans hu)).1
    rw [Finset.card_sdiff_of_subset hSQ, hQcard, hScard]
    exact squareStripCount u h

end SigmaModel

module

public import SigmaModel.Defs.Spins
import Mathlib.Tactic.Ring

/-!
# A step towards another site on a torus

General lemmas for `GapBoundarySum` (P2:L5782–5783): two distinct sites of a torus with both
periods at least two have a neighbour of the first which is closer to the second.
-/

public section

namespace SigmaModel.GapBoundarySum

/-- A nonzero residue has a unit step towards zero. -/
theorem exists_unit_step {w : ℕ} [NeZero w] (hw : 2 ≤ w) (a : ZMod w) (ha : a ≠ 0) :
    ∃ e : ZMod w, e.valMinAbs.natAbs = 1 ∧
      (a - e).valMinAbs.natAbs + 1 ≤ a.valMinAbs.natAbs := by
  set k := a.valMinAbs.natAbs with hk
  have hk0 : k ≠ 0 := by
    rw [hk, Ne, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero]
    exact ha
  have hk2 : k ≤ w / 2 := ZMod.natAbs_valMinAbs_le a
  have hone : (1 : ZMod w).valMinAbs.natAbs = 1 := by
    have h := ZMod.valMinAbs_natCast_of_le_half (n := w) (a := 1) (by omega)
    rw [Nat.cast_one] at h
    rw [h]
    rfl
  have hsmall : ((k - 1 : ℕ) : ZMod w).valMinAbs.natAbs = k - 1 := by
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega)]
    exact Int.natAbs_natCast _
  have hcast : ((k - 1 : ℕ) : ZMod w) = (k : ZMod w) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsign : a = (k : ZMod w) ∨ a = -(k : ZMod w) := by
    have h := ZMod.coe_valMinAbs a
    rcases Int.natAbs_eq a.valMinAbs with h' | h' <;> rw [h', ← hk] at h
    · left
      simpa using h.symm
    · right
      simpa using h.symm
  rcases hsign with h | h
  · refine ⟨1, hone, ?_⟩
    have : a - 1 = ((k - 1 : ℕ) : ZMod w) := by rw [hcast, h]
    rw [this, hsmall]
    omega
  · refine ⟨-1, by rw [ZMod.natAbs_valMinAbs_neg, hone], ?_⟩
    have : a - -1 = -((k - 1 : ℕ) : ZMod w) := by
      rw [hcast, h]
      ring
    rw [this, ZMod.natAbs_valMinAbs_neg, hsmall]
    omega

/-- Two distinct sites: a neighbour of the first is closer to the second. -/
theorem exists_neighbour_closer {t w : ℕ} [NeZero t] [NeZero w] (ht : 2 ≤ t) (hw : 2 ≤ w)
    (x y : Site t w) (hxy : x ≠ y) :
    ∃ x' : Site t w, siteDist x x' = 1 ∧ siteDist x' y + 1 ≤ siteDist x y := by
  have h : x.1 - y.1 ≠ 0 ∨ x.2 - y.2 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not, sub_eq_zero, sub_eq_zero] at h
    exact hxy (Prod.ext h.1 h.2)
  rcases h with h | h
  · obtain ⟨e, he, hlt⟩ := exists_unit_step ht _ h
    refine ⟨(x.1 - e, x.2), ?_, ?_⟩
    · simp [siteDist, he]
    · simp only [siteDist, sub_right_comm x.1 e y.1]
      omega
  · obtain ⟨e, he, hlt⟩ := exists_unit_step hw _ h
    refine ⟨(x.1, x.2 - e), ?_, ?_⟩
    · simp [siteDist, he]
    · simp only [siteDist, sub_right_comm x.2 e y.2]
      omega

end SigmaModel.GapBoundarySum

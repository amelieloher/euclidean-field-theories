module

public import SigmaModel.Defs.Excess.Rows

/-!
# Separated bands from intervals of one coordinate (used by GapPairsFail, P2:L6003–6005)

General facts on `CountBandsSeparated`: two sets whose coordinates lie in two intervals of a lifted
coordinate, `t` steps apart in both cyclic directions, are separated, and separated bands are
disjoint.
-/

public section

namespace SigmaModel.GapPairsFail

/-- Two sets whose sites lie at depths in two intervals of one coordinate, `t` steps apart in
both cyclic directions, are separated bands. The depth may run in either direction. -/
theorem bands_of_depth {R : ℕ} (t : ℕ) (S T : Finset (Site R R)) (first : Bool) (o : ZMod R)
    (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) (p1 q1 p2 q2 : ℤ)
    (hS : ∀ x ∈ S, ∃ d : ℤ, p1 ≤ d ∧ d ≤ q1 ∧
      (if first then x.1 else x.2) = o + ((sgn * d : ℤ) : ZMod R))
    (hT : ∀ x ∈ T, ∃ d : ℤ, p2 ≤ d ∧ d ≤ q2 ∧
      (if first then x.1 else x.2) = o + ((sgn * d : ℤ) : ZMod R))
    (h1 : p1 ≤ q1) (h2 : p2 ≤ q2) (h12 : q1 + t ≤ p2) (h21 : q2 + t ≤ p1 + R) :
    CountBandsSeparated t S T := by
  have cast : ∀ {n : ℕ} {z : ℤ}, (n : ℤ) = z → (n : ZMod R) = (z : ZMod R) := by
    intro n z h
    rw [← h, Int.cast_natCast]
  refine Or.inr (Or.inr ?_)
  rcases hsgn with rfl | rfl
  · refine ⟨first, o + (p1 : ZMod R), (q1 - p1).toNat, (q2 - p2).toNat, (p2 - q1).toNat,
      (p1 + R - q2).toNat, by omega, by omega, by omega, ?_, ?_⟩
    · intro x hx
      obtain ⟨d, hd1, hd2, hd⟩ := hS x hx
      refine ⟨(d - p1).toNat, by omega, ?_⟩
      rw [hd, cast (n := (d - p1).toNat) (z := d - p1) (by omega)]
      push_cast
      ring
    · intro x hx
      obtain ⟨d, hd1, hd2, hd⟩ := hT x hx
      refine ⟨(d - p2).toNat, by omega, ?_⟩
      rw [hd, cast (n := (q1 - p1).toNat + (p2 - q1).toNat + (d - p2).toNat) (z := d - p1)
        (by omega)]
      push_cast
      ring
  · refine ⟨first, o - (q1 : ZMod R), (q1 - p1).toNat, (q2 - p2).toNat, (R - q2 + p1).toNat,
      (p2 - q1).toNat, by omega, by omega, by omega, ?_, ?_⟩
    · intro x hx
      obtain ⟨d, hd1, hd2, hd⟩ := hS x hx
      refine ⟨(q1 - d).toNat, by omega, ?_⟩
      rw [hd, cast (n := (q1 - d).toNat) (z := q1 - d) (by omega)]
      push_cast
      ring
    · intro x hx
      obtain ⟨d, hd1, hd2, hd⟩ := hT x hx
      refine ⟨(q2 - d).toNat, by omega, ?_⟩
      rw [hd, cast (n := (q1 - p1).toNat + (R - q2 + p1).toNat + (q2 - d).toNat)
        (z := q1 + R - d) (by omega)]
      push_cast
      rw [ZMod.natCast_self]
      ring

/-- Bands which are separated by at least one step are disjoint. -/
theorem disjoint_of_bands {R t : ℕ} [NeZero R] {S T : Finset (Site R R)} (ht : 1 ≤ t)
    (h : CountBandsSeparated t S T) : Disjoint S T := by
  rcases h with rfl | rfl | ⟨first, o, a, b, j, k, hsum, hj, hk, hS, hT⟩
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_right _
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi, e⟩ := hS x hx
  obtain ⟨i', hi', e'⟩ := hT x hx'
  have h := congrArg ZMod.val (add_left_cancel (e.symm.trans e'))
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  omega

end SigmaModel.GapPairsFail

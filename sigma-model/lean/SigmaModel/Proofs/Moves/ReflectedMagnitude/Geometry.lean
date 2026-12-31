module

public import SigmaModel.Defs.Moves.Reflection
public import SigmaModel.Proofs.Compact.Fold.CenteredCast
public import SigmaModel.Proofs.Compact.Quartic.Geometry

/-! Geometry of the clamping in CompactReflectedMagnitude (P2:L1212–1217). -/

public section

namespace SigmaModel.CompactReflectedMagnitude

open Compact

variable {R : ℕ} [NeZero R]

/-- The distance traversed from the held endpoint in the doubled interval. -/
def excursion (m k : ℕ) : ℕ := min k (2 * m - k)

def clampAxis (a : ZMod R) (m : ℕ) (shifted : Bool) (k : ℕ) (x : ZMod R) : ZMod R :=
  let j := min k (excursion m (x - doubleStart a m shifted).val)
  held a m + (if returnRight a m then (j : ZMod R) else -(j : ZMod R))

def doubleInterval (a : ZMod R) (m : ℕ) (shifted : Bool) : Finset (ZMod R) :=
  (Finset.range (2 * m + 1)).image fun j : ℕ => doubleStart a m shifted + (j : ZMod R)

theorem excursion_le (m j : ℕ) : excursion m j ≤ m := by
  unfold excursion
  omega

omit [NeZero R] in
theorem clampAxis_full (a : ZMod R) (m : ℕ) (shifted : Bool) :
    clampAxis a m shifted m = reflectedAxis a m shifted := by
  funext x
  let j := (x - doubleStart a m shifted).val
  have hj : excursion m j ≤ m := excursion_le m j
  unfold clampAxis reflectedAxis
  change held a m + (if returnRight a m then ((min m (excursion m j) : ℕ) : ZMod R)
    else -((min m (excursion m j) : ℕ) : ZMod R)) = _
  rw [min_eq_right hj]
  by_cases h : 2 * m < j
  · have hz : excursion m j = 0 := by unfold excursion; omega
    change _ = if 2 * m < j then held a m else _
    rw [ite_eq_left h, hz]
    simp
  · change _ = if 2 * m < j then held a m else
      a + ((if returnRight a m then excursion m j else m - excursion m j : ℕ) : ZMod R)
    rw [ite_eq_right h]
    cases hr : returnRight a m
    · simp [held, hr, Nat.cast_sub hj]
      abel
    · simp [held, hr]

omit [NeZero R] in
@[simp] theorem clampAxis_zero (a : ZMod R) (m : ℕ) (shifted : Bool) (x : ZMod R) :
    clampAxis a m shifted 0 x = held a m := by
  simp [clampAxis]

omit [NeZero R] in
theorem doubleInterval_card (a : ZMod R) (m : ℕ) (shifted : Bool) :
    (doubleInterval a m shifted).card ≤ 2 * m + 1 := by
  unfold doubleInterval
  exact Finset.card_image_le.trans (by simp)

omit [NeZero R] in
theorem doubleInterval_nonempty (a : ZMod R) (m : ℕ) (shifted : Bool) :
    (doubleInterval a m shifted).Nonempty := by
  unfold doubleInterval
  refine ⟨doubleStart a m shifted + (0 : ZMod R),
    Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
  simp

theorem clampAxis_outside (a : ZMod R) (m : ℕ) (shifted : Bool) (k : ℕ)
    (x : ZMod R) (hx : x ∉ doubleInterval a m shifted) :
    clampAxis a m shifted k x = held a m := by
  have h : 2 * m < (x - doubleStart a m shifted).val := by
    by_contra! hn
    apply hx
    refine Finset.mem_image.mpr ⟨(x - doubleStart a m shifted).val, ?_, ?_⟩
    · simp; omega
    · rw [ZMod.natCast_zmod_val]; abel
  have hz : excursion m (x - doubleStart a m shifted).val = 0 := by
    unfold excursion
    omega
  simp [clampAxis, hz]

private theorem excursion_step (m j : ℕ) :
    ((excursion m (j + 1) : ℤ) - excursion m j).natAbs ≤ 1 := by
  unfold excursion
  omega

private theorem clamp_step_index (m k j : ℕ) :
    (((min k (excursion m (j + 1)) : ℕ) : ℤ) - min k (excursion m j)).natAbs ≤ 1 := by
  have h := excursion_step m j
  omega

omit [NeZero R] in
private theorem clamp_step_mod {m k j : ℕ} (hm : 2 * m < R) (hj : j < R) :
    (((min k (excursion m ((j + 1) % R)) : ℕ) : ℤ) - min k (excursion m j)).natAbs ≤ 1 := by
  by_cases h : j + 1 < R
  · rw [Nat.mod_eq_of_lt h]
    exact clamp_step_index m k j
  · have he : j + 1 = R := by omega
    rw [he, Nat.mod_self]
    unfold excursion
    omega

omit [NeZero R] in
private theorem signedOffset_dist (a : ZMod R) (b : Bool) (i j : ℕ)
    (h : ((i : ℤ) - j).natAbs ≤ 1) :
    (a + (if b then (i : ZMod R) else -(i : ZMod R)) -
      (a + (if b then (j : ZMod R) else -(j : ZMod R)))).valMinAbs.natAbs ≤ 1 := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [show a + -(i : ZMod R) - (a + -(j : ZMod R)) =
        ((-((i : ℤ) - j) : ℤ) : ZMod R) by push_cast; abel]
    exact (CompactFold.natAbs_valMinAbs_intCast_le _).trans (by omega)
  · simp only [ite_true]
    rw [show a + (i : ZMod R) - (a + (j : ZMod R)) =
        (((i : ℤ) - j : ℤ) : ZMod R) by push_cast; abel]
    exact (CompactFold.natAbs_valMinAbs_intCast_le _).trans h

theorem clampAxis_adjacent (a : ZMod R) (m : ℕ) (shifted : Bool) (k : ℕ)
    (hR : 2 * m < R) (hR' : 1 < R) (x : ZMod R) :
    (clampAxis a m shifted k (x + 1) - clampAxis a m shifted k x).valMinAbs.natAbs ≤ 1 := by
  let j := (x - doubleStart a m shifted).val
  have hnext : (x + 1 - doubleStart a m shifted).val = (j + 1) % R := by
    rw [show x + 1 - doubleStart a m shifted = (x - doubleStart a m shifted) + 1 by abel,
      ZMod.val_add]
    have : Fact (1 < R) := ⟨hR'⟩
    rw [ZMod.val_one]
  unfold clampAxis
  rw [hnext]
  apply signedOffset_dist
  exact clamp_step_mod (m := m) (k := k) (j := j) hR (ZMod.val_lt _)

omit [NeZero R] in
theorem clampAxis_succ (a : ZMod R) (m : ℕ) (shifted : Bool) (k : ℕ) (x : ZMod R) :
    (clampAxis a m shifted (k+1) x - clampAxis a m shifted k x).valMinAbs.natAbs ≤ 1 := by
  unfold clampAxis
  apply signedOffset_dist
  omega

end SigmaModel.CompactReflectedMagnitude



module

public import SigmaModel.Defs.Spins

/-! A cyclic interval depth estimate for the short ends and long sides at P2:L5851–5853. -/

public section

namespace SigmaModel.GapPieceInteraction

/-- An exterior point is at least the interior depth away in the cyclic distance. -/
theorem intervalDepth_le {w n i d : ℕ} (o y : ZMod w)
    (hl : d ≤ i + 1) (hr : i + d ≤ n)
    (hy : ∀ j < n, y ≠ o + (j : ZMod w)) :
    d ≤ (o + (i : ZMod w) - y).valMinAbs.natAbs := by
  by_contra! h
  let a := (o + (i : ZMod w) - y).valMinAbs
  change a.natAbs < d at h
  have h₁ : (0 : ℤ) ≤ (i : ℤ) - a := by omega
  have h₂ : ((i : ℤ) - a).toNat < n := by omega
  apply hy _ h₂
  have hcast : (((i : ℤ) - a).toNat : ZMod w) = ((i : ℤ) - a : ℤ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ZMod w)) (Int.toNat_of_nonneg h₁)
  rw [hcast, Int.cast_sub, Int.cast_natCast]
  have ha : (a : ZMod w) = o + (i : ZMod w) - y := ZMod.coe_valMinAbs _
  rw [ha]
  abel

end SigmaModel.GapPieceInteraction

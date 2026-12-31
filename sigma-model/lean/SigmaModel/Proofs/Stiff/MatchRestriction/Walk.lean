module

public import Mathlib.Data.ZMod.ValMinAbs

/-!
# A residue whose neighbours avoid the cut keeps its distance from it

General lemma on `ZMod R`, used for the margins in `MatchRestriction` (Paper 2, P2:L1976–1980).
-/

public section

namespace SigmaModel.MatchRestriction

/-- If all residues within `s` of `v` have representatives in `[1, R - 2]`, then that of `v` is in
`[s + 1, R - 2 - s]`. -/
theorem val_margin_of_forall_near {R : ℕ} [NeZero R] (v : ZMod R) (s : ℕ)
    (h : ∀ w : ZMod R, (w - v).valMinAbs.natAbs ≤ s → 1 ≤ w.val ∧ w.val + 2 ≤ R) :
    s + 1 ≤ v.val ∧ v.val + s + 2 ≤ R := by
  induction s with
  | zero =>
    have := h v (by simp)
    omega
  | succ s ih =>
    have ih' := ih fun w hw => h w (by omega)
    have hk : (((s + 1 : ℕ) : ZMod R)).valMinAbs.natAbs = s + 1 := by
      rw [ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
    have hval : (((s + 1 : ℕ) : ZMod R)).val = s + 1 := ZMod.val_natCast_of_lt (by omega)
    have down := h (v - ((s + 1 : ℕ) : ZMod R)) (by
      rw [sub_sub_cancel_left, ZMod.natAbs_valMinAbs_neg, hk])
    have up := h (v + ((s + 1 : ℕ) : ZMod R)) (by rw [add_sub_cancel_left, hk])
    rw [ZMod.val_sub (by omega), hval] at down
    rw [ZMod.val_add_of_lt (by omega), hval] at up
    omega

end SigmaModel.MatchRestriction

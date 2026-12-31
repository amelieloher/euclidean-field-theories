module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Lifting an offset through floor division on a cyclic group (P2:L5759–5764)

If the quotient by `d` of a point of `ℤ/dR` is within `r` of `x` in `ℤ/R`, then the point is
`d x` plus an integer offset of size at most `d (r+1)`, also when the torus is wrapped.
-/

public section

namespace SigmaModel.TiltWindowTower

theorem exists_offset {R R' d r : ℕ} [NeZero R] [NeZero R'] (h : R' = d * R) (hd : 0 < d)
    (z : ZMod R') (x : ZMod R)
    (hz : (((z.val / d : ℕ) : ZMod R) - x).valMinAbs.natAbs ≤ r) :
    ∃ a : ℤ, a.natAbs ≤ d * (r + 1) ∧ z = ((d * x.val : ℕ) : ZMod R') + (a : ZMod R') := by
  set e : ℤ := (((z.val / d : ℕ) : ZMod R) - x).valMinAbs with he
  refine ⟨d * e + (z.val % d : ℕ), ?_, ?_⟩
  · have h1 : z.val % d < d := Nat.mod_lt _ hd
    have h2 := Int.natAbs_add_le ((d : ℤ) * e) ((z.val % d : ℕ) : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
    have h3 : d * e.natAbs ≤ d * r := Nat.mul_le_mul_left d hz
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hdvd : (R : ℤ) ∣ ((z.val / d : ℕ) : ℤ) - (x.val : ℤ) - e := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, he, ZMod.coe_valMinAbs,
        sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have h0 : ((R' : ℕ) : ZMod R') = 0 := ZMod.natCast_self R'
    have hR : ((d : ℕ) : ZMod R') * (R : ZMod R') = 0 := by
      rw [← Nat.cast_mul, ← h, h0]
    have hq := congrArg (fun n : ℤ => (n : ZMod R')) ht
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at hq
    have hzv : z = (d : ZMod R') * ((z.val / d : ℕ) : ZMod R') + ((z.val % d : ℕ) : ZMod R') := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
    conv_lhs => rw [hzv]
    simp only [Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    linear_combination (d : ZMod R') * hq + (t : ZMod R') * hR

end SigmaModel.TiltWindowTower

module

public import YMFlow.M2.Statements.OneLoop

/-!
# YMFlow.Lib.Critical.XM3

Library subject `Critical`: successors of three declarations of
`Critical/RY4`–`RY6`, restated with the same types under imports that M2 may use (no open Appendix-B module, no M3 statement):

- `coarseChart_one` (successor of `YMFlow.Lib.Critical.chart_one`, RY4; proof of `M2.Proofs.FixedField.P1.coarseChart_one`)
- `cellT_proj` (successor of `YMFlow.Lib.Critical.cellT_pr`, RY5; proof of RY5)
- `cellZ_coarseZ_m2` (successor of `YMFlow.Lib.Critical.cellZ_coarseZ`, RY6; proof of `M2.Proofs.FixedField.P2.cellZ_coarseZ`)
-/

public section

namespace YMFlow.Lib.Critical

open YMFlow

variable {N : ℕ}

theorem coarseChart_one {R : Type} [CommRing R] (F : Field R (SU N) → ℝ) :
    M2.coarseChart F 1 = fun B : Field R (Lie N) => F (expField B) := by
  funext B
  simp only [M2.coarseChart]
  congr 1
  funext e
  simp [expMul, expField]

theorem cellT_proj {b : ℕ} {Lc Lf : ℕ+} (hL : (Lf : ℕ) = b * Lc) (x : Pt ℤ) :
    M2.cellT b Lc (proj Lf x) = proj Lc (M2.cellZ b x) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hL; exact Lf.pos.ne' hL
  funext α
  show ((((proj Lf x α).val / b : ℕ)) : ZMod (Lc : ℕ)) = ((x α / (b : ℤ) : ℤ) : ZMod (Lc : ℕ))
  have h1 : (((proj Lf x α).val : ℕ) : ℤ) = x α % ((Lf : ℕ) : ℤ) := ZMod.val_intCast _
  have h2 : (((proj Lf x α).val / b : ℕ) : ℤ) = x α % ((Lf : ℕ) : ℤ) / b := by rw [Int.natCast_div, h1]
  rw [← Int.cast_natCast, h2, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨x α / ((Lf : ℕ) : ℤ), ?_⟩
  have e : x α = x α % ((Lf : ℕ) : ℤ) + b * ((Lc : ℕ) * (x α / ((Lf : ℕ) : ℤ))) := by
    have h3 := Int.emod_add_mul_ediv (x α) ((Lf : ℕ) : ℤ)
    have h4 : ((Lf : ℕ) : ℤ) = b * (Lc : ℕ) := by exact_mod_cast hL
    rw [← mul_assoc, ← h4]; exact h3.symm
  have h5 : x α / (b : ℤ) = x α % ((Lf : ℕ) : ℤ) / b + (Lc : ℕ) * (x α / ((Lf : ℕ) : ℤ)) := by
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ hb'
  rw [h5]; ring

theorem cellZ_coarseZ_m2 {b : ℕ} (hb : 0 < b) (y : Pt ℤ) : M2.cellZ b (coarseZ b y) = y := by
  funext α
  simp only [M2.cellZ, coarseZ]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hb.ne')

end YMFlow.Lib.Critical

end

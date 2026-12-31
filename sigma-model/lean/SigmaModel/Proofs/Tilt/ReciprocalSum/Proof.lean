module

public import SigmaModel.Statements.Tilt.Growth
public import SigmaModel.Proofs.Tilt.ReciprocalSum.Sequence
public import SigmaModel.Proofs.Tools.Chain.Setup

/-!
# l.tilt.growth: the reciprocal sum (`TiltReciprocalSum`), P2:L5524–5528

The clock bounds of the chain give the increments of the strengths and their comparison with
`H + J - i`; the period error at step `i` is at most `exp(-c) ^ (J - i)`, since the reference side
there is at least `J - i`. The sum is then `exists_abs_sum_inv_sub_log_le`.
-/

public section

open Real SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel

namespace TiltReciprocalSum

/-- The reference side after step `i` is at least the number `J - i` of remaining steps. -/
theorem sub_le_sideAt_true (s : Schedule) (hs : s.Valid) {i : ℕ} (hi : i < s.J) :
    s.J - i ≤ s.sideAt true (i + 1) := by
  have hL : 2 ≤ s.L := hs.2.1
  have hlast : 3 ≤ s.sideAt true s.J := hs.2.2.2.2.2.2.2.2.1 true s.J le_rfl
  simp only [Schedule.sideAt, ite_true, referenceSide, Nat.sub_self, pow_zero, mul_one]
    at hlast ⊢
  have h1 : s.J - i ≤ 2 ^ (s.J - (i + 1)) := by
    have := Nat.lt_two_pow_self (n := s.J - (i + 1))
    omega
  calc s.J - i ≤ s.L ^ (s.J - (i + 1)) := h1.trans (Nat.pow_le_pow_left hL _)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

/-- The period error is geometric in the number of remaining steps. -/
theorem exp_neg_sideAt_le (s : Schedule) (hs : s.Valid) {c : ℝ} (hc : 0 ≤ c) {i : ℕ}
    (hi : i < s.J) :
    Real.exp (-c * s.sideAt true (i + 1)) ≤ Real.exp (-c) ^ (s.J - i) := by
  rw [← Real.exp_nat_mul, mul_comm ((s.J - i : ℕ) : ℝ)]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hc))
  exact_mod_cast sub_le_sideAt_true s hs hi

theorem proof : TiltReciprocalSum.Stmt := by
  intro n L hn hL C C₁ c ρ hC _ hc hρ hρ1
  obtain ⟨K, hK, hsum⟩ := exists_abs_sum_inv_sub_log_le
    (Tools.stiffGamma_nonneg hn (show 1 ≤ L by omega)) hC hρ.le hρ1
    (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  refine ⟨K, hK, ?_⟩
  intro s hs D hsn hsL hD lo hi hlohi
  obtain ⟨⟨-, -, hbpos, hratio⟩, -, hH, hinc, hcomp, -⟩ := hD
  refine hsum (fun k => D.b k) s.H s.J lo.val hi.val hs.2.2.2.2.1 hlohi
    (Nat.le_of_lt_succ hi.isLt) (fun i hiJ => ⟨hH i hiJ, (hcomp i hiJ).2⟩) (fun i hiJ => ?_)
  have hbi : 0 < D.b i := hbpos i hiJ.le
  constructor
  · have h := (le_div_iff₀ hbi).mp (hratio i hiJ).1
    push_cast
    linarith
  · have h := hinc ⟨i, hiJ⟩
    rw [hsn, hsL] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact add_le_add le_rfl (exp_neg_sideAt_le s hs hc.le hiJ)

end TiltReciprocalSum

end SigmaModel

module

public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

public section

namespace YMFlow.M1.Side

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.Weak.Stmt N ε K → _root_.YMFlow.Side.Stmt N ε K := by
  intro N ε K hweak F m hm
  have hb : (1 : ℝ) < K.b := by
    exact_mod_cast (show 1 < K.b from lt_of_lt_of_le (by decide : 1 < 3) K.three_le_b)
  have hk : 0 < kappa N := by
    have hN : (0 : ℝ) < N := by
      exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) K.two_le_N)
    unfold kappa
    have := Real.pi_pos
    positivity
  have hβ : F.βs m ≤ 2 * hseq N K.b K.βstar F.n m + 2 * (kappa N * Real.log K.b) := by
    cases m with
    | zero =>
      have hlog := mul_pos hk (Real.log_pos hb)
      linarith only [F.hi, hlog]
    | succ j =>
      have hprev := (hm.2 j (Nat.lt_succ_self j)).2
      have hstep : 2 * hseq N K.b K.βstar F.n j =
          2 * hseq N K.b K.βstar F.n (j + 1) + 2 * (kappa N * Real.log K.b) := by
        simp only [hseq, Nat.cast_succ]
        ring
      exact ((hweak F j hm).1.le.trans hprev).trans_eq hstep
  refine ⟨hβ, ?_, ?_⟩
  · have hL : (1 : ℝ) ≤ (F.L' : ℕ) := by
      exact_mod_cast (Nat.succ_le_of_lt F.L'.pos)
    simp only [Flow.side, sideAt, PNat.mk_coe, Nat.cast_mul, Nat.cast_pow]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hb.le) (F.n - m))
  · have hmle : m ≤ F.n := hm.1
    have hexp : Real.exp (((F.n - m : ℕ) : ℝ) * Real.log K.b) = (K.b : ℝ) ^ (F.n - m) := by
      rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hb)]
    rw [← hexp, Real.exp_le_exp, div_le_iff₀' hk, Nat.cast_sub hmle]
    unfold hseq at hβ
    linarith only [hβ]

end YMFlow.M1.Side

module

public import YMFlow.M1.Proofs.Symbols.GreenBound2
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13

/-!
# `Green`: the terms `z ≠ 0`
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow Matrix

theorem term_le {b : ℕ} (hb : Odd b) (r j : ℕ) (k : Dir → ℝ) (hk : k ∈ kbox) {z : Pt ℤ}
    (hz : z ∈ centredCube (b ^ j)) (hz0 : z ≠ 0) (i : Dir) :
    ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 / hsq (fineMom b j k z) ≤
      2 ^ (8 * r) / 4 * ((b : ℝ) ^ j) ^ 4 * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) := by
  have hbj : Odd (b ^ j) := hb.pow
  have hLpos : (0 : ℝ) < (b : ℝ) ^ j := by have := hb.pos; positivity
  have hκ : fineMom b j k z ∈ kbox := Lib.Haar.fineMom_mem_kbox hbj hz hk
  have ht := alias_entry_le b r j hb k hk z hκ i
  have hn := alias_norm_lower b j hb k hk z
  have hzs := Lib.Misc.one_le_zsq hz0
  have hπ := Real.pi_pos
  have h1 : (Real.pi * Real.sqrt (Analytic.zsq z) / (b : ℝ) ^ j) ^ 2 ≤ Lib.Misc.sqn (fineMom b j k z) := by
    have h2 := pow_le_pow_left₀ (by positivity) hn 2
    refine h2.trans (le_of_eq ?_)
    unfold kEuc Lib.Misc.sqn
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3 : Real.pi ^ 2 * Analytic.zsq z / ((b : ℝ) ^ j) ^ 2 ≤ Lib.Misc.sqn (fineMom b j k z) := by
    refine le_trans (le_of_eq ?_) h1
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have h4 : 4 / ((b : ℝ) ^ j) ^ 2 ≤ hsq (fineMom b j k z) := by
    have := hsq_ge hκ
    have h5 : 4 / ((b : ℝ) ^ j) ^ 2 ≤ 4 / Real.pi ^ 2 * (Real.pi ^ 2 * Analytic.zsq z / ((b : ℝ) ^ j) ^ 2) := by
      have : 4 / Real.pi ^ 2 * (Real.pi ^ 2 * Analytic.zsq z / ((b : ℝ) ^ j) ^ 2) =
          4 * Analytic.zsq z / ((b : ℝ) ^ j) ^ 2 := by field_simp
      rw [this]
      gcongr
      nlinarith
    exact h5.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans this)
  have hpos : 0 < 4 / ((b : ℝ) ^ j) ^ 2 := by positivity
  set P : ℝ := ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r with hP
  have hP0 : 0 ≤ P := by positivity
  have hP2 : P ^ 2 = ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ (2 * r) := by
    rw [hP, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun α _ => by rw [← pow_mul, mul_comm]
  have ht2 : ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 ≤ (2 ^ (4 * r) * (b : ℝ) ^ j * P) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ht 2
  calc ‖tdiag b r j i (fineMom b j k z)‖ ^ 2 / hsq (fineMom b j k z)
      ≤ (2 ^ (4 * r) * (b : ℝ) ^ j * P) ^ 2 / (4 / ((b : ℝ) ^ j) ^ 2) :=
        div_le_div₀ (by positivity) ht2 hpos h4
    _ = 2 ^ (8 * r) / 4 * ((b : ℝ) ^ j) ^ 4 * P ^ 2 := by
        have : (2 : ℝ) ^ (8 * r) = (2 ^ (4 * r)) ^ 2 := by rw [← pow_mul]; ring_nf
        rw [this]
        field_simp
    _ = _ := by rw [hP2]

end YMFlow.M1.Symbols

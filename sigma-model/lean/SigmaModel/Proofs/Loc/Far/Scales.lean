module

public import SigmaModel.Statements.Loc.Bonds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform scale comparisons used in LocDerivativeFar (L2878, L2976–L3021). -/

public section

namespace SigmaModel.LocFar

private theorem gammaNonnegative {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    0 ≤ stiffGamma n L := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  unfold stiffGamma
  exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)

/-- Bounds on successive strengths from the common scale interval. -/
theorem strengthRatio {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {s : StepScales n} (hsL : s.L = L) (hsH : 2 ≤ s.H) {j : ℕ} (hj : j ≤ s.N)
    {b : ℕ → ℝ} (h : ∀ i ≤ j, s.InRange i (b i)) :
    1 ≤ 4 + 2 * stiffGamma n L ∧
    ∀ i < j, b i ≤ (4 + 2 * stiffGamma n L) * b (i + 1) := by
  have hγ := gammaNonnegative hn hL
  refine ⟨by linarith, ?_⟩
  intro i hi
  have hi' : i + 1 ≤ j := by omega
  have hn' : s.N - i = s.N - (i + 1) + 1 := by omega
  have hadd : s.h i = s.h (i + 1) + stiffGamma n L := by
    simp only [StepScales.h, stepH, hsL]
    rw [hn', Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
  have ht : 2 ≤ s.h (i + 1) := by
    simp only [StepScales.h, stepH, hsL]
    exact hsH.trans (le_add_of_nonneg_right (by positivity))
  have hb : 1 ≤ b (i + 1) := (by linarith : 1 ≤ s.h (i + 1) / 2).trans (h _ hi').1
  calc
    b i ≤ 2 * s.h i := (h _ hi.le).2
    _ ≤ 4 * b (i + 1) + (2 * stiffGamma n L) * b (i + 1) := by
      rw [hadd]
      have hγb := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * stiffGamma n L by positivity)
      linarith [(h _ hi').1]
    _ = _ := (add_mul ..).symm

private theorem logScale {h b : ℝ} (hb : Real.exp 4 ≤ b) (hlo : h / 2 ≤ b) (hhi : b ≤ 2 * h) :
    4 ≤ Real.log b ∧ Real.log b / 2 ≤ Real.log h ∧ Real.log h ≤ 2 * Real.log b := by
  have hbpos : 0 < b := (Real.exp_pos _).trans_le hb
  have hhpos : 0 < h := by linarith
  have hlog : 4 ≤ Real.log b := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos _) hb
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlow := Real.log_le_log hbpos hhi
  have hhigh : Real.log h ≤ Real.log (2 * b) :=
    Real.log_le_log hhpos (by linarith)
  rw [Real.log_mul (by norm_num) hhpos.ne'] at hlow
  rw [Real.log_mul (by norm_num) hbpos.ne'] at hhigh
  exact ⟨hlog, by linarith, by linarith⟩

/-- The walk scale, threshold and signed-weight budget at a large in-range strength. -/
theorem scaleComparisons {n : ℕ} (s : StepScales n) {i : ℕ} {b : ℝ}
    (hP : 1000 ≤ s.P) (hb : Real.exp 4 ≤ b) (hrange : s.InRange i b) :
    1 ≤ s.M i ∧ (s.M i : ℝ) ≤ 5 * Real.log b ^ 2 ∧
      (Real.sqrt b)⁻¹ ≤ s.u i ∧ s.ω i ≤ Real.exp (-(Real.log b) ^ 100) := by
  let h := s.h i
  let y := Real.log h
  let z := Real.log b
  have ⟨hz, hyz, hzy⟩ := logScale hb hrange.1 hrange.2
  have hy : 2 ≤ y := by linarith
  have hh : 0 < h := by
    have hbpos := (Real.exp_pos 4).trans_le hb
    linarith [hrange.2]
  have hM : s.M i = ⌈y ^ 2⌉₊ := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact Nat.ceil_pos.mpr (by positivity)
  · rw [hM]
    refine (Nat.ceil_lt_add_one (sq_nonneg y)).le.trans ?_
    nlinarith [mul_nonneg (show 0 ≤ 2 * z - y by linarith)
      (show 0 ≤ 2 * z + y by linarith)]
  · have hp : 2 ≤ y ^ s.P := (hy.trans_eq (Real.rpow_one y).symm).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have hbpos := (Real.exp_pos 4).trans_le hb
    have hsqrt : Real.sqrt h ≤ Real.sqrt b * 2 := by
      have hfour : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simpa only [Real.sqrt_mul hbpos.le, hfour] using
        Real.sqrt_le_sqrt (show h ≤ b * 4 by linarith [hrange.1])
    change (Real.sqrt b)⁻¹ ≤ y ^ s.P / Real.sqrt h
    apply (le_div_iff₀ (Real.sqrt_pos.2 hh)).2
    exact ((inv_mul_le_iff₀ (Real.sqrt_pos.2 hbpos)).2 hsqrt).trans hp
  · change Real.exp (-(y ^ s.P) ^ (1 / 4 : ℝ)) ≤ Real.exp (-(z ^ 100))
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, ← Real.rpow_mul (show 0 ≤ y by linarith)]
    have hzy' : z ≤ y ^ 2 := by
      have := mul_nonneg (show 0 ≤ y - z / 2 by linarith) (show 0 ≤ y + z / 2 by linarith)
      nlinarith [mul_nonneg (show 0 ≤ z by linarith) (show 0 ≤ z - 4 by linarith)]
    calc
      z ^ 100 ≤ (y ^ 2) ^ 100 := pow_le_pow_left₀ (by linarith) hzy' _
      _ = y ^ (200 : ℝ) := by rw [← pow_mul, ← Real.rpow_natCast]; norm_num
      _ ≤ y ^ (s.P * (1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end SigmaModel.LocFar

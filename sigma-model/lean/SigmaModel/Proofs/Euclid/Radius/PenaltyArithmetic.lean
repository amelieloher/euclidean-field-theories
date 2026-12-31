module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Pointwise penalty test bound
P2:L2554–2557, with explicit constants on the set f ≤ 2j.
-/

public section

namespace SigmaModel.EuclidRadius

theorem penalty_pointwise (j : ℕ) (f q P : ℝ)
    (hf : 0 ≤ f) (hq : f ≤ q) (hP : 0 ≤ P) (hSmall : f ≤ 2*(j : ℝ) → q ≤ P) :
    (1+f)^(j+1) ≤
      2*((1+f)^j*q-(j : ℝ)*(1+f)^(j-1)*q) + (1+f)^j +
      ((2*j+1 : ℕ) : ℝ)^(j+1) + 2*(j : ℝ)*((2*j+1 : ℕ) : ℝ)^j*P := by
  let H := 1+f
  let K := ((2*j+1 : ℕ) : ℝ)
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH0 : 0 ≤ H := by linarith
  have hK : 1 ≤ K := by dsimp [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hK0 : 0 ≤ K := by linarith
  have hq0 := hf.trans hq
  change H^(j+1) ≤ 2*(H^j*q-(j : ℝ)*H^(j-1)*q) + H^j +
    K^(j+1) + 2*(j : ℝ)*K^j*P
  by_cases hh : 2*(j : ℝ) ≤ f
  · have h1 : 2*(j : ℝ)*H^(j-1) ≤ H^j := by
      cases j with
      | zero => simp
      | succ j =>
        rw [Nat.succ_sub_one, pow_succ, mul_comm (H^j)]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hH0 _)
        dsimp [H]
        linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hq0
    have h3 := mul_le_mul_of_nonneg_left hq (pow_nonneg hH0 j)
    have h4 : 0 ≤ K^(j+1) + 2*(j : ℝ)*K^j*P := by positivity
    rw [pow_succ]
    dsimp [H] at *
    nlinarith
  · have hHK : H ≤ K := by dsimp [H, K]; push_cast; linarith
    have h1 := pow_le_pow_left₀ hH0 hHK (j+1)
    have h2 : H^(j-1) ≤ K^j :=
      (pow_le_pow_left₀ hH0 hHK _).trans (pow_le_pow_right₀ hK (Nat.sub_le _ _))
    have h3 := mul_le_mul h2 (hSmall (le_of_lt (lt_of_not_ge hh))) hq0 (pow_nonneg hK0 _)
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) j)
    have h5 : 0 ≤ H^j*q := by positivity
    have h6 : 0 ≤ H^j := by positivity
    linarith

end SigmaModel.EuclidRadius

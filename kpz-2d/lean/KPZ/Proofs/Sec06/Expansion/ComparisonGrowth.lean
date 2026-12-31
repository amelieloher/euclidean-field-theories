module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Absorbing the polynomial and exponential factors in the comparison
window (Step 4 of the proof of Theorem 6.4). -/

namespace KPZ.Expansion

/-- All factors outside the Gaussian exponential grow at most
exponentially in the recursion length. -/
public theorem comparisonPrefactor_exponential {A A₀ C α : ℝ} (hA : 1 ≤ A)
    (hA₀ : 1 ≤ A₀) (hC : 1 ≤ C) (hα : 0 ≤ α) (K : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N j : ℕ}, j ≤ K →
      (((K:ℝ)+1)*C)^(N+1) * (A*(1+(N:ℝ))^A * (A₀ * Real.exp (2*α*N)))^j *
        ((N:ℝ)+1) ≤ Real.exp (B*((N:ℝ)+1)) := by
  let R := ((K:ℝ)+1)*C
  let B := R + (K:ℝ)*(2*A+A₀+2*α) + 1
  have hR : 0 < R := by positivity
  have hB : 0 < B := by positivity
  refine ⟨B,hB,?_⟩
  intro N j hj
  let X := (N:ℝ)+1
  have hX : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hXn : 0 ≤ X := zero_le_one.trans hX
  have hA₁ : 0 ≤ A := zero_le_one.trans hA
  have hA₂ : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hAexp : A ≤ Real.exp A := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hA₀exp : A₀ ≤ Real.exp A₀ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hRexp : R ≤ Real.exp R := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hXexp : X ≤ Real.exp X := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hnX : (N:ℝ) ≤ X := le_add_of_nonneg_right zero_le_one
  have hpow : (1+(N:ℝ))^A ≤ Real.exp (A*X) := by
    rw [Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    rw [mul_comm (Real.log _)]
    apply mul_le_mul_of_nonneg_left _ hA₁
    rw [add_comm]
    exact (Real.log_le_sub_one_of_pos (by positivity : 0 < X)).trans (sub_le_self _ zero_le_one)
  have hL : A*(1+(N:ℝ))^A*(A₀*Real.exp (2*α*N)) ≤
      Real.exp ((2*A+A₀+2*α)*X) := by
    calc
      _ ≤ Real.exp A * Real.exp (A*X) * (Real.exp A₀ * Real.exp (2*α*N)) := by
        exact mul_le_mul (mul_le_mul hAexp hpow (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right hA₀exp (Real.exp_pos _).le) (by positivity) (by positivity)
      _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_left hX hA₁
        have h₂ := mul_le_mul_of_nonneg_left hX hA₂
        have h₃ := mul_le_mul_of_nonneg_left hnX (by positivity : 0 ≤ 2*α)
        nlinarith only [h₁,h₂,h₃]
  have hE : 1 ≤ Real.exp ((2*A+A₀+2*α)*X) := Real.one_le_exp_iff.mpr (by positivity)
  have hpow' : (A*(1+(N:ℝ))^A*(A₀*Real.exp (2*α*N)))^j ≤
      Real.exp ((2*A+A₀+2*α)*X)^K :=
    (pow_le_pow_left₀ (by positivity) hL j).trans (pow_le_pow_right₀ hE hj)
  change R^(N+1) * _ * X ≤ _
  calc
    _ ≤ (Real.exp R)^(N+1) * Real.exp ((2*A+A₀+2*α)*X)^K * Real.exp X := by
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hR.le hRexp _) hpow'
        (by positivity) (by positivity)) hXexp hXn (by positivity)
    _ = _ := by
      simp only [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_add,Nat.cast_one]
      congr 1
      dsimp only [B,X]
      ring

end KPZ.Expansion

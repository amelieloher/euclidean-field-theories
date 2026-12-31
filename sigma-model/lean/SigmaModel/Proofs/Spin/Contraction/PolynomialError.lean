module

public import SigmaModel.Proofs.Spin.Contraction.Scales
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Absorbing the exceptional-event errors

L3445, L3456, L3470. The Gaussian exceptional probability decays faster
than every fixed power of the noise times a chart polynomial.
-/

public section

namespace SigmaModel.SpinContraction

open Filter

/-- A fourth-power exponential tail beats an arbitrary power of the strength. -/
theorem tail_noise_small (m k : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ →
      C * σ ^ m * Real.exp (-c * σ ^ 4) ≤ ε * spinNoise b ^ k := by
  let j := m + 1
  let D := C * (Nat.factorial j : ℝ) / (c / 2) ^ j
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (max ((k : ℝ) / (c / 2)) (D / ε)))
  let b₀ := Real.exp (2 * M)
  have hb₀ : 1 < b₀ := Real.one_lt_exp_iff.2 (by
    have h := (le_max_left (1 : ℝ) _).trans_lt hM
    exact mul_pos (by norm_num) (zero_lt_one.trans h))
  refine ⟨b₀, hb₀, fun b σ hb hσ => ?_⟩
  have hbpos : 0 < b := (Real.exp_pos _).trans_le hb
  have hlog : 2 * M ≤ Real.log b := by
    have H := Real.log_le_log (Real.exp_pos (2 * M)) hb
    simpa only [b₀, Real.log_exp] using H
  have hσM : (M : ℝ) ≤ σ := by linarith
  have hσ₁ : 1 ≤ σ := (le_max_left _ _).trans (hM.le.trans hσM)
  have hk : (k : ℝ) ≤ (c / 2) * σ := by
    rw [mul_comm (c / 2)]
    apply (div_le_iff₀ (half_pos hc)).mp
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (hM.le.trans hσM))
  have hpow : (k : ℝ) * (Real.log b / 2) ≤ (c / 2) * σ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_right hk (zero_le_one.trans hσ₁)
    have h₂ : σ ^ 2 ≤ σ ^ 4 := by
      rw [show σ ^ 4 = σ ^ 2 * σ ^ 2 by ring]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hσ₁)
    calc
      _ ≤ (k : ℝ) * σ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ (c / 2) * σ ^ 2 := by nlinarith only [h₁]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (half_pos hc).le
  have he : Real.exp (-(c / 2) * σ ^ 4) ≤ spinNoise b ^ k := by
    have hnoise : spinNoise b ^ k = b ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
      rw [spinNoise, Real.sqrt_eq_rpow, ← Real.rpow_neg hbpos.le, ← Real.rpow_mul_natCast hbpos.le]
    rw [hnoise, Real.rpow_def_of_pos hbpos]
    apply Real.exp_le_exp.mpr
    linarith only [hpow]
  have hp : C * σ ^ m * Real.exp (-(c / 2) * σ ^ 4) ≤ ε := by
    have hσ₀ : 0 < σ := zero_lt_one.trans_le hσ₁
    have H := Real.pow_div_factorial_le_exp ((c / 2) * σ ^ 4)
      (by positivity) j
    have hpow' : σ ^ j ≤ (σ ^ 4) ^ j :=
      pow_le_pow_left₀ hσ₀.le (le_self_pow₀ hσ₁ (by norm_num)) _
    have h' : (c / 2) ^ j * σ ^ j / (Nat.factorial j : ℝ) ≤
        Real.exp ((c / 2) * σ ^ 4) := by
      rw [mul_pow] at H
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' (by positivity))
        (Nat.cast_nonneg _)).trans H
    have hD' : D ≤ ε * σ := by
      rw [mul_comm ε σ]
      apply (div_le_iff₀ hε).mp
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (hM.le.trans hσM))
    rw [show -(c / 2) * σ ^ 4 = -((c / 2) * σ ^ 4) by ring, Real.exp_neg,
      ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h' hε.le)
    have hd' : C * (Nat.factorial j : ℝ) ≤ ε * σ * (c / 2) ^ j := by
      dsimp only [D] at hD'
      exact (div_le_iff₀ (by positivity : 0 < (c / 2) ^ j)).1 hD'
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < (Nat.factorial j : ℝ))).2
    have HH := mul_le_mul_of_nonneg_right hd' (pow_nonneg hσ₀.le m)
    dsimp only [j] at HH ⊢
    rw [pow_succ σ m] at *
    nlinarith only [HH]
  calc
    _ = (C * σ ^ m * Real.exp (-(c / 2) * σ ^ 4)) *
        Real.exp (-(c / 2) * σ ^ 4) := by
      rw [mul_assoc (C * σ ^ m), ← Real.exp_add]
      congr 2
      ring
    _ ≤ ε * spinNoise b ^ k := mul_le_mul hp he (Real.exp_nonneg _) hε.le

end SigmaModel.SpinContraction

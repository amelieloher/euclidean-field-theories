module

public import SigmaModel.Proofs.Cal.CancelAnalytic.Scales
public import SigmaModel.Proofs.Spin.Contraction.Scales

/-!
# Strength comparability and patch powers for CalCancelContraction, P2:L4947–4961
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Cal

/-- Any fixed power of the logarithmic patch radius times the coarse cutoff tends to zero. -/
theorem patch_power_small (D : ℝ) (hD : 0 < D) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀,
      (1 + (⌈D*logScale b⌉₊ : ℝ))^p * b^(-(1/4 : ℝ)) ≤ δ := by
  obtain ⟨b₀, hb₀, hh⟩ := SpinContraction.noise_mul_log_pow_small (2*p)
    (show 0 < δ^2/(D+2)^(2*p) by positivity)
  refine ⟨max b₀ 2, hb₀.le.trans (le_max_left _ _), fun b hb => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have hbpos : 0 < b := by linarith
  have hl : 0 ≤ logScale b := Real.log_nonneg (by linarith)
  have hl' : logScale b ≤ 2*Real.log b := by
    have h := Real.log_le_log (show 0 < 2+b by linarith) (show 2+b ≤ b^2 by nlinarith)
    rwa [Real.log_pow] at h
  have hm : 1 + (⌈D*logScale b⌉₊ : ℝ) ≤ (D+2)*(1+logScale b) :=
    (show 1 + (⌈D*logScale b⌉₊ : ℝ) ≤ D*logScale b+2 by
      linarith [Nat.ceil_lt_add_one (mul_nonneg hD.le hl)]).trans (by nlinarith)
  have hσ : 1 + logScale b ≤ 2 * (1+Real.log b) := by linarith
  have hsmall := hh b (1+logScale b) ((le_max_left _ _).trans hb) (by linarith) hσ
  have hsmall' := (le_div_iff₀ (by positivity : 0 < (D+2)^(2*p))).1 hsmall
  have hpow : (b^(-(1/4 : ℝ)))^2 = spinNoise b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le, show -(1/4 : ℝ) * (2 : ℕ) = -(1/2) by
      norm_num, Real.rpow_neg hbpos.le, ← Real.sqrt_eq_rpow]
    rfl
  have hcomp :
      (1 + (⌈D*logScale b⌉₊ : ℝ))^(2*p) * spinNoise b ≤ δ^2 := by
    calc
      _ ≤ ((D+2)*(1+logScale b))^(2*p) * spinNoise b := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _)
          (by unfold spinNoise; positivity)
      _ ≤ _ := by
        rw [mul_pow]
        nlinarith only [hsmall']
  have hnon : 0 ≤ (1 + (⌈D*logScale b⌉₊ : ℝ))^p * b^(-(1/4 : ℝ)) := by positivity
  rw [two_mul, pow_add, ← sq, ← hpow, ← mul_pow] at hcomp
  exact le_of_pow_le_pow_left₀ two_ne_zero hδ.le hcomp

/-- A conditional strength comparable to the starting strength supplies a uniform bound
on the inverse-root scale and the exponential wall error. -/
theorem comparable_noise {b bi T c : ℝ}
    (hb : 1 ≤ b) (hi : 1 ≤ bi) (hT : 0 < T) (hc : 0 < c) (h : b / T ≤ bi) :
    bi^(-(1/2 : ℝ)) ≤ T^(1/2 : ℝ) * b^(-(1/2 : ℝ)) ∧
      Real.exp (-c*bi) ≤ (T/c) * b^(-(1/2 : ℝ)) := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hipos : 0 < bi := zero_lt_one.trans_le hi
  have h1 : bi^(-(1/2 : ℝ)) ≤ (b/T)^(-(1/2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)
  constructor
  · refine h1.trans_eq ?_
    rw [Real.div_rpow hbpos.le hT.le, Real.rpow_neg hT.le, div_inv_eq_mul, mul_comm]
  · have he : c*bi ≤ Real.exp (c*bi) := (le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)
    have h2 : c*(b/T) ≤ Real.exp (c*bi) :=
      (mul_le_mul_of_nonneg_left h hc.le).trans he
    have h3 := inv_le_inv₀ (Real.exp_pos (c*bi)) (by positivity : 0 < c*(b/T))
    rw [show -c * bi = -(c*bi) by ring, Real.exp_neg]
    refine (h3.2 h2).trans ?_
    have h4 : b⁻¹ ≤ b^(-(1/2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
    calc (c*(b/T))⁻¹ = (T/c)*b⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end SigmaModel.CalCancelContraction


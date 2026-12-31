module

public import SigmaModel.Proofs.Lift.ResampleCoupled.Strength
public import Mathlib.Basic.ENNReal.Real

/-! Absorption of the geometric contraction and the exceptional bond tails, L3842. -/

public section

open scoped ENNReal

namespace SigmaModel.ResampleCoupled

/-- Comparison of an inverse power when one scale is a fixed multiple of another. -/
theorem inverse_power_compare {a B d x : ℝ} (ha : 0 ≤ a) (hB : 0 < B)
    (hd : 0 < d) (hx : 0 < x) (h : x ≤ d * B) :
    B ^ (-a) ≤ d ^ a * x ^ (-a) := by
  have h' := Real.rpow_le_rpow_of_nonpos hx h (neg_nonpos.mpr ha)
  rw [Real.mul_rpow hd.le hB.le] at h'
  have hdp : 0 < d ^ a := Real.rpow_pos_of_pos hd _
  rw [Real.rpow_neg hd.le, inv_mul_eq_div] at h'
  exact (div_le_iff₀ hdp).mp h' |>.trans_eq (mul_comm _ _)

private theorem ofReal_half : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- Sum of the per-step exceptional probability under the half-step contraction. -/
theorem half_contract_budget (r : ℕ) (d ε : ℝ≥0∞) :
    (1/2 : ℝ≥0∞) * ((1/2 : ℝ≥0∞)^r*d + 4*ε) + 2*ε =
      (1/2 : ℝ≥0∞)^(r+1)*d + 4*ε := by
  have h : (1/2 : ℝ≥0∞) * 4 = 2 := by
    rw [← ofReal_half, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  rw [mul_add, ← mul_assoc, ← mul_assoc, h, pow_succ]
  ring

/-- The final probability budget, with the remaining strength cancelling in the
expected initial chord term. -/
theorem merge_budget (a C₀ C₁ E D Cg B c : ℝ) (h : ℕ)
    (ha : 0 < a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E)
    (hD : 0 < D) (hB : 1 ≤ B) (hc : 0 ≤ c)
    (hc' : c ≤ 2*C₁*Real.sqrt B)
    (hscale : 1+(h:ℝ) ≤ D*B)
    (hgeom : (1/2:ℝ)^(h/2) ≤ Cg*(1+(h:ℝ))^(-a)) :
    ENNReal.ofReal (18*c) *
        ((1/2:ℝ≥0∞)^(h/2) * ENNReal.ofReal (C₀*B^(-(1/2:ℝ))) +
          4 * ENNReal.ofReal (E*B^(-(a+1)))) + ENNReal.ofReal (E*B^(-(a+1))) ≤
      ENNReal.ofReal ((36*C₁*C₀*Cg + (144*C₁*E+E)*D^a)*(1+(h:ℝ))^(-a)) := by
  have hBp : 0 < B := by linarith
  have hpow : 0 ≤ B ^ (-(a+1)) := Real.rpow_nonneg hBp.le _
  have hnoise : 0 ≤ B ^ (-(1/2:ℝ)) := Real.rpow_nonneg hBp.le _
  have hsqrt : 0 < Real.sqrt B := Real.sqrt_pos.2 hBp
  have hcancel : Real.sqrt B * B ^ (-(1/2:ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hBp]
    norm_num
  have hBE : Real.sqrt B * B ^ (-(a+1)) ≤ B ^ (-a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hBp]
    exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hBE' : B ^ (-(a+1)) ≤ B ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  have hBscale := inverse_power_compare ha.le hBp hD (by positivity : 0 < 1+(h:ℝ)) hscale
  have hgeom' : (1/2:ℝ≥0∞)^(h/2) = ENNReal.ofReal ((1/2:ℝ)^(h/2)) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [ofReal_half]
  rw [hgeom', ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)^(h/2)),
    show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsum : 0 ≤ (1/2:ℝ)^(h/2)*(C₀*B^(-(1/2:ℝ))) + 4*(E*B^(-(a+1))) := by positivity
  calc
    _ ≤ 18*(2*C₁*Real.sqrt B) *
        ((1/2:ℝ)^(h/2)*(C₀*B^(-(1/2:ℝ))) + 4*(E*B^(-(a+1)))) +
        E*B^(-(a+1)) := by gcongr
    _ = 36*C₁*C₀*(1/2:ℝ)^(h/2) +
        144*C₁*E*(Real.sqrt B * B^(-(a+1))) + E*B^(-(a+1)) := by
      calc
        _ = 36*C₁*C₀*(1/2:ℝ)^(h/2)*(Real.sqrt B * B^(-(1/2:ℝ))) +
            144*C₁*E*(Real.sqrt B * B^(-(a+1))) + E*B^(-(a+1)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    _ ≤ 36*C₁*C₀*(Cg*(1+(h:ℝ))^(-a)) + 144*C₁*E*B^(-a) + E*B^(-a) := by
      gcongr
    _ ≤ _ := by
      calc
        _ ≤ 36*C₁*C₀*(Cg*(1+(h:ℝ))^(-a)) + 144*C₁*E*(D^a*(1+(h:ℝ))^(-a)) +
            E*(D^a*(1+(h:ℝ))^(-a)) := by gcongr
        _ = _ := by ring

end SigmaModel.ResampleCoupled

module

public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Proofs.Spin.Source.GaussianRadiusTail

/-! L3683–L3687. The Gaussian radius tail supplies all the moment losses
for the cutoff expansion. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory Bg SpinSource
open scoped ENNReal

/-- A radius probability smaller than the ninety-sixth noise power
absorbs the three moment losses and the bounded tilt density. -/
theorem cutoff_tail_budgets (g K : ℝ) (hg : 0 < g) (hg' : g ≤ 1/2)
    (hKg : K*g^2 ≤ 1) (a b : ℝ≥0∞)
    (ha : a ≤ ENNReal.ofReal (g^96))
    (hb : b ≤ ENNReal.ofReal 16 * a) :
    a^((1:ℝ)/8) * ENNReal.ofReal K ≤ ENNReal.ofReal (g^6) ∧
    a^((1:ℝ)/4) * ENNReal.ofReal K ≤ ENNReal.ofReal (g^6/2) ∧
    a^((1:ℝ)/2) * ENNReal.ofReal K ≤ ENNReal.ofReal (g^6/2) ∧
    b^((1:ℝ)/2) * ENNReal.ofReal (2*K) ≤ ENNReal.ofReal (g^6) := by
  have hg₁ : g ≤ 1 := by linarith
  have hpow (p : ℝ) (k : ℕ) (hp : 0 ≤ p) (hk : (96:ℝ)*p = k) :
      a^p ≤ ENNReal.ofReal (g^k) := by
    refine (ENNReal.rpow_le_rpow ha hp).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
      ← Real.rpow_natCast g 96,← Real.rpow_mul hg.le]
    norm_num at hk ⊢
    rw [hk,Real.rpow_natCast]
  have hp8 := hpow (1/8) 12 (by norm_num) (by norm_num)
  have hp4 := hpow (1/4) 24 (by norm_num) (by norm_num)
  have hp2 := hpow (1/2) 48 (by norm_num) (by norm_num)
  have hb' : b ≤ ENNReal.ofReal (16*g^96) :=
    (hb.trans (mul_le_mul_right ha _)).trans_eq
      (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)])
  have hb2 : b^((1:ℝ)/2) ≤ ENNReal.ofReal (4*g^48) := by
    refine (ENNReal.rpow_le_rpow hb' (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast g 96,
      ← Real.rpow_mul hg.le]
    norm_num
  have hKp (k : ℕ) (hk : 2 ≤ k) : g^k*K ≤ g^(k-2) := by
    rw [← Nat.sub_add_cancel hk,pow_add,Nat.add_sub_cancel]
    calc
      _ = g^(k-2)*(K*g^2) := by ring
      _ ≤ g^(k-2)*1 := mul_le_mul_of_nonneg_left hKg (by positivity)
      _ = _ := mul_one _
  have h9 : g^9 ≤ g^6/8 := by
    rw [show (9:ℕ)=6+3 by decide,pow_add]
    have h := pow_le_pow_left₀ hg.le hg' 3
    nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hg.le 6)]
  have hg22 := (hKp 24 (by decide)).trans
    ((pow_le_pow_of_le_one hg.le hg₁ (by decide : 9 ≤ 24-2)).trans h9)
  have hg46 := (hKp 48 (by decide)).trans
    ((pow_le_pow_of_le_one hg.le hg₁ (by decide : 9 ≤ 48-2)).trans h9)
  constructor
  · refine (mul_le_mul_left hp8 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((hKp 12 (by decide)).trans
      (pow_le_pow_of_le_one hg.le hg₁ (by decide)))
  refine ⟨?_,?_,?_⟩
  · refine (mul_le_mul_left hp4 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hg22.trans (by linarith [pow_nonneg hg.le 6]))
  · refine (mul_le_mul_left hp2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hg46.trans (by linarith [pow_nonneg hg.le 6]))
  · refine (mul_le_mul_left hb2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hg46])

end SigmaModel.SpinCovarianceProof

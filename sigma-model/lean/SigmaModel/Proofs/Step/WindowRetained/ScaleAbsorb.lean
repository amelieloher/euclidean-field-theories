module

public import SigmaModel.Statements.Exp.Scales
public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! Absorb polynomial factors in the spatial and Gaussian tails,
LowWindowRetainedBound, L2030–L2060. -/

public section

namespace SigmaModel.WindowRetained

theorem eps_six_mul_strength (X : StepData) (hb : 1 ≤ X.b) :
    X.eps ^ 6 * X.b ^ 3 = 1 := by
  unfold StepData.eps
  rw [inv_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by linarith : 0 ≤ X.b)]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by linarith))

/-- An exponential spatial tail absorbs both polynomial strength factors and six
powers of the small coupling. -/
theorem spatial_tail_absorb {X : StepData} {s a b : ℕ} {J C c : ℝ}
    (h : X.IsLarge s J) (hJ : 1 ≤ J) (_hC : 0 ≤ C) (hCJ : C ≤ J)
    (ha : a ≤ s) (hb : b + 3 ≤ s) (hc : J⁻¹ ≤ c) :
    C * X.big ^ a * X.b ^ b * Real.exp (-c * X.M) ≤ X.eps ^ 6 := by
  have hbig := h.normal.big
  have hstrength := h.normal.strength
  have hr : Real.exp (-c * X.M) ≤ Real.exp (-(X.M : ℝ) / J) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) X.M)]
  have hmul : C * X.big ^ a * X.b ^ b * Real.exp (-c * X.M) * X.b ^ 3 ≤ 1 := by
    calc
      _ = C * X.big ^ a * X.b ^ (b + 3) * Real.exp (-c * X.M) := by
        rw [pow_add]
        ring
      _ ≤ J * X.big ^ s * X.b ^ s * Real.exp (-(X.M : ℝ) / J) := by gcongr
      _ ≤ 1 := h.tail
  apply le_of_mul_le_mul_right _ (by positivity : 0 < X.b ^ 3)
  rw [eps_six_mul_strength X hstrength]
  exact hmul

/-- The identical absorption for the Gaussian tail. -/
theorem gaussian_tail_absorb {X : StepData} {s a b : ℕ} {J C c : ℝ}
    (h : X.IsLarge s J) (hJ : 1 ≤ J) (_hC : 0 ≤ C) (hCJ : C ≤ J)
    (ha : a ≤ s) (hb : b + 3 ≤ s) (hc : J⁻¹ ≤ c) :
    C * X.big ^ a * X.b ^ b * Real.exp (-c * X.p ^ 2) ≤ X.eps ^ 6 := by
  have hbig := h.normal.big
  have hstrength := h.normal.strength
  have hr : Real.exp (-c * X.p ^ 2) ≤ Real.exp (-X.p ^ 2 / J) := by
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg X.p)]
  have hmul : C * X.big ^ a * X.b ^ b * Real.exp (-c * X.p ^ 2) * X.b ^ 3 ≤ 1 := by
    calc
      _ = C * X.big ^ a * X.b ^ (b + 3) * Real.exp (-c * X.p ^ 2) := by
        rw [pow_add]
        ring
      _ ≤ J * X.big ^ s * X.b ^ s * Real.exp (-X.p ^ 2 / J) := by gcongr
      _ ≤ 1 := h.gauss
  apply le_of_mul_le_mul_right _ (by positivity : 0 < X.b ^ 3)
  rw [eps_six_mul_strength X hstrength]
  exact hmul

end SigmaModel.WindowRetained


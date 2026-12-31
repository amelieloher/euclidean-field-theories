module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The dependence of the kernel of `γ₂` on `α`

Background for (e.upper.log) of Lemma 19.2, paper `paper/phi44eps.tex`, lines 8068–8074: a bound for the increment in `α` of `1/(m^α (1 + m^α + z^α)²)` for `0 < m ≤ 1`, `z > 0`,
in place of the derivative. It is linear in `α - 3/2`, with the singularity `m^{-9/5}`.
-/

public section

namespace Phi44Eps.Proofs.GammaConstant

/-- `x^{3/2} - x^{3/2+δ} ≤ δ x^{3/2} log(1/x)`. -/
private theorem rpow_sub_le {x δ : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) - x ^ (3 / 2 + δ) ≤ δ * (x ^ (3 / 2 : ℝ) * Real.log x⁻¹) := by
  have h1 : 1 - δ * Real.log x⁻¹ ≤ x ^ δ := by
    rw [Real.rpow_def_of_pos hx, Real.log_inv]
    linarith [Real.add_one_le_exp (Real.log x * δ)]
  rw [Real.rpow_add hx]
  nlinarith [Real.rpow_pos_of_pos hx (3 / 2)]

private theorem rpow_sub_le_self {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) : x ^ (3 / 2 : ℝ) - x ^ (3 / 2 + δ) ≤ δ := by
  rcases le_or_gt 1 x with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h (show (3 / 2 : ℝ) ≤ 3 / 2 + δ by linarith)]
  · refine (rpow_sub_le hx).trans (mul_le_of_le_one_right hδ ?_)
    have h1 : Real.log x⁻¹ ≤ x⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.2 hx)).trans (by linarith)
    have h2 : x ^ (3 / 2 : ℝ) ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_ge hx h.le (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    calc x ^ (3 / 2 : ℝ) * Real.log x⁻¹ ≤ x * x⁻¹ := mul_le_mul h2 h1 (Real.log_nonneg ((one_le_inv₀ hx).2 h.le)) hx.le
      _ = 1 := mul_inv_cancel₀ hx.ne'

/-- The increment of `m^{-α}`. -/
private theorem inv_rpow_sub_le {m δ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10) :
    (m ^ (3 / 2 + δ))⁻¹ ≤ (m ^ (3 / 2 : ℝ))⁻¹ + 5 * δ * m ^ (-(9 / 5) : ℝ) := by
  have hu := Real.rpow_pos_of_pos hm (3 / 2)
  have hv := Real.rpow_pos_of_pos hm (3 / 2 + δ)
  have hL : Real.log m⁻¹ ≤ 5 * m ^ (-(1 / 5) : ℝ) := by
    have h := Real.log_le_rpow_div (inv_pos.2 hm).le (show (0 : ℝ) < 1 / 5 by norm_num)
    rw [Real.inv_rpow hm.le, ← Real.rpow_neg hm.le] at h
    linarith
  have hL0 : 0 ≤ Real.log m⁻¹ := Real.log_nonneg ((one_le_inv₀ hm).2 hm1)
  have h1 : (m ^ (3 / 2 + δ))⁻¹ - (m ^ (3 / 2 : ℝ))⁻¹ ≤ δ * Real.log m⁻¹ * (m ^ (3 / 2 + δ))⁻¹ := by
    rw [inv_sub_inv hv.ne' hu.ne', div_le_iff₀ (by positivity)]
    calc _ ≤ δ * (m ^ (3 / 2 : ℝ) * Real.log m⁻¹) := rpow_sub_le hm
      _ = _ := by field_simp
  have h2 : (m ^ (3 / 2 + δ))⁻¹ ≤ m ^ (-(8 / 5) : ℝ) := by
    rw [← Real.rpow_neg hm.le]
    exact Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)
  have h3 : δ * Real.log m⁻¹ * (m ^ (3 / 2 + δ))⁻¹ ≤ δ * (5 * m ^ (-(1 / 5) : ℝ)) * m ^ (-(8 / 5) : ℝ) := by gcongr
  have h4 : m ^ (-(1 / 5) : ℝ) * m ^ (-(8 / 5) : ℝ) = m ^ (-(9 / 5) : ℝ) := by rw [← Real.rpow_add hm]; norm_num
  calc _ ≤ (m ^ (3 / 2 : ℝ))⁻¹ + δ * (5 * m ^ (-(1 / 5) : ℝ)) * m ^ (-(8 / 5) : ℝ) := by linarith
    _ = _ := by rw [← h4]; ring

/-- `S⁻²` is Lipschitz on `[1,∞)`. -/
private theorem inv_sq_le {S T δ : ℝ} (hS : 1 ≤ S) (hT : 1 ≤ T) (h : S ≤ T + 2 * δ) (hδ : 0 ≤ δ) : (T ^ 2)⁻¹ ≤ (S ^ 2)⁻¹ + 4 * δ := by
  have hS0 : 0 < S := by linarith
  have hT0 : 0 < T := by linarith
  have hs1 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
  have ht1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hs : 0 < S⁻¹ := inv_pos.2 hS0
  have ht : 0 < T⁻¹ := inv_pos.2 hT0
  have h1 : T⁻¹ - S⁻¹ ≤ 2 * δ := by
    rw [inv_sub_inv hT0.ne' hS0.ne', div_le_iff₀ (by positivity)]
    have : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le hT hS
    nlinarith
  rw [← inv_pow, ← inv_pow]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ T⁻¹ + S⁻¹), mul_le_mul_of_nonneg_left (by linarith : T⁻¹ + S⁻¹ ≤ 2) hδ]

/-- **The increment in `α`.** -/
theorem kernel_increment {m z α : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hz : 0 < z) (hα : 3 / 2 ≤ α) (hα1 : α ≤ 8 / 5) :
    1 / (m ^ α * (1 + m ^ α + z ^ α) ^ 2) ≤
      1 / (m ^ (3 / 2 : ℝ) * (1 + m ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ)) ^ 2) + 9 * (α - 3 / 2) * m ^ (-(9 / 5) : ℝ) := by
  obtain ⟨δ, rfl⟩ : ∃ δ, α = 3 / 2 + δ := ⟨α - 3 / 2, by ring⟩
  have hδ : 0 ≤ δ := by linarith
  have h1 := inv_rpow_sub_le hm hm1 hδ (by linarith)
  have h2 := rpow_sub_le_self hm hδ
  have h3 := rpow_sub_le_self hz hδ
  have hu := Real.rpow_pos_of_pos hm (3 / 2)
  have hv := Real.rpow_pos_of_pos hm (3 / 2 + δ)
  have hw := Real.rpow_pos_of_pos hz (3 / 2)
  have hw' := Real.rpow_pos_of_pos hz (3 / 2 + δ)
  have hT : 1 ≤ 1 + m ^ (3 / 2 + δ) + z ^ (3 / 2 + δ) := by linarith
  have h4 := inv_sq_le (S := 1 + m ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ)) (by linarith) hT (by linarith) hδ
  have h5 : (m ^ (3 / 2 : ℝ))⁻¹ ≤ m ^ (-(9 / 5) : ℝ) := by
    rw [← Real.rpow_neg hm.le]; exact Real.rpow_le_rpow_of_exponent_ge hm hm1 (by norm_num)
  have h6 : ((1 + m ^ (3 / 2 + δ) + z ^ (3 / 2 + δ)) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hT)
  have hX : 0 ≤ ((1 + m ^ (3 / 2 + δ) + z ^ (3 / 2 + δ)) ^ 2)⁻¹ := by positivity
  have h7 : 0 < m ^ (-(9 / 5) : ℝ) := by positivity
  rw [add_sub_cancel_left, one_div, one_div, mul_inv, mul_inv]
  generalize ((1 + m ^ (3 / 2 + δ) + z ^ (3 / 2 + δ)) ^ 2)⁻¹ = X' at h4 h6 hX ⊢
  generalize ((1 + m ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ)) ^ 2)⁻¹ = X at h4 ⊢
  generalize m ^ (-(9 / 5) : ℝ) = P at *
  have hu' := inv_pos.2 hu
  generalize (m ^ (3 / 2 : ℝ))⁻¹ = U at h1 h5 hu' ⊢
  have hv' := inv_pos.2 hv
  generalize (m ^ (3 / 2 + δ))⁻¹ = V at h1 hv' ⊢
  calc V * X' ≤ (U + 5 * δ * P) * X' := by gcongr
    _ = U * X' + 5 * δ * P * X' := by ring
    _ ≤ U * (X + 4 * δ) + 5 * δ * P * 1 := by gcongr
    _ = U * X + 4 * δ * U + 5 * δ * P := by ring
    _ ≤ U * X + 4 * δ * P + 5 * δ * P := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.GammaConstant

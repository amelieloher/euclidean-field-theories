module

public import SigmaModel.Proofs.Step.WindowRetained.PowerBudget
public import Mathlib.Tactic.Ring

/-! Common polynomial exponents for the three retained physical terms,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

/-- A unit added to a polynomial budget costs one further power. -/
theorem one_add_power_budget {T : ℝ} (hT : 2 ≤ T) (p : ℕ) :
    1 + T^p ≤ T^(p+1) := by
  have h₁ : 1 ≤ T^p := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left hT (pow_nonneg (by linarith : 0 ≤ T) p)]

theorem local_budget_power {T : ℝ} (hT : 65540 ≤ T) :
    T^8 * (1 + T^10207)^2 ≤ T^100000 := by
  have H := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + T^10207)
    (one_add_power_budget (show 2 ≤ T by linarith) 10207) 2
  calc
    _ ≤ T^8 * (T^(10207+1))^2 := mul_le_mul_of_nonneg_left H
      (pow_nonneg (by linarith) _)
    _ = T^20424 := by rw [← pow_mul,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem matrix_budget_power {T b : ℝ} (hT : 65540 ≤ T) (hb : |b| ≤ T) :
    5^8 * (1+|b|) * ((2^8*(1+2^16))*T*(T^1802)^4)^5 ≤ T^100000 := by
  have hT₀ : 0 ≤ T := by linarith
  have h₁ : (5:ℝ)^8 ≤ T^2 :=
    (by norm_num : (5:ℝ)^8 ≤ 65540^2).trans (pow_le_pow_left₀ (by norm_num) hT 2)
  have h₂ : 1+|b| ≤ T^2 := (add_le_add (le_refl 1) hb).trans
    (by simpa using one_add_power_budget (show 2 ≤ T by linarith) 1)
  have h₃ : (2:ℝ)^8*(1+2^16) ≤ T^2 :=
    (by norm_num : (2:ℝ)^8*(1+2^16) ≤ 65540^2).trans
      (pow_le_pow_left₀ (by norm_num) hT 2)
  calc
    _ ≤ T^2 * T^2 * (T^2*T*(T^1802)^4)^5 := by gcongr
    _ = T^36059 := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

/-- Graph-mask derivatives pay a fixed power of the number of bonds,
the inverse gap and the spin-jet budget. -/
theorem graph_mask_power {T C t : ℝ} (hT : 65540 ≤ T) (hC : 1 ≤ C) (hCT : C ≤ T)
    (ht : 0 < t) (htT : t⁻¹ ≤ T) {e : ℝ} (he : 0 ≤ e) (heT : e ≤ T) :
    ((1+e)*(C*t⁻¹^8*(T^600)^16))^8 ≤ T^76888 := by
  have hT₀ : 0 ≤ T := by linarith
  have h₁ : 1+e ≤ T^2 := (add_le_add (le_refl 1) heT).trans
    (by simpa using one_add_power_budget (show 2 ≤ T by linarith) 1)
  calc
    _ ≤ (T^2*(T*T^8*(T^600)^16))^8 := by gcongr
    _ = _ := by simp only [← pow_mul]; ring

/-- The polynomial term includes its graph masks and the compensated template. -/
theorem poly_budget_power {T b M : ℝ} (hT : 65540 ≤ T) (hb : 1 ≤ b)
    (hbT : b ≤ T) (hM : 0 ≤ M) (hMT : M ≤ T^76888) :
    b^2 * (2^8*M*(7*3^8*(2^8*((1+2^16)*(T^600)^3)^2)^3)) ≤ T^100000 := by
  have hc₁ : (7:ℝ)*3^8 ≤ T^2 :=
    (by norm_num : (7:ℝ)*3^8 ≤ 65540^2).trans
      (pow_le_pow_left₀ (by norm_num) hT 2)
  have hc₂ : (2:ℝ)^8 ≤ T := (by norm_num : (2:ℝ)^8 ≤ 65540).trans hT
  have hc₃ : (1:ℝ)+2^16 ≤ T := (by norm_num : (1:ℝ)+2^16 ≤ 65540).trans hT
  calc
    _ ≤ T^2 * (T*T^76888*(T^2*(T*(T*(T^600)^3)^2)^3)) := by
      gcongr
    _ = T^87702 := by simp only [← pow_mul]; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

/-- The attachment derivatives and both retained powers have a common fixed-power
majorant. -/
theorem attachment_budget_power {T C t e : ℝ} (hT : 65540 ≤ T)
    (hC : 1 ≤ C) (hCT : C ≤ T) (ht : 0 < t) (htT : t⁻¹ ≤ T)
    (he : 0 ≤ e) (heT : e ≤ T) :
    ((1+e)*(C*t⁻¹^8*(T^74)^128))^8 ≤ T^75864 := by
  have h₁ : 1+e ≤ T^2 := (add_le_add (le_refl 1) heT).trans
    (by simpa using one_add_power_budget (show 2 ≤ T by linarith) 1)
  calc
    _ ≤ (T^2*(T*T^8*(T^74)^128))^8 := by gcongr
    _ = _ := by simp only [← pow_mul]; ring

end SigmaModel.WindowRetained

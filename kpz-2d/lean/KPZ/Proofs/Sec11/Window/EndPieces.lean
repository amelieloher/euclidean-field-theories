module

public import KPZ.Proofs.Sec11.Window.Localization

/-! # Comparing the end pieces at two common cuts -/

open Set

namespace KPZ.WindowProof

private theorem abs_kinetic_sub (p q d e ζ R : ℝ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hR : 1 ≤ R) (hd : ζ ≤ d) (he : ζ ≤ e)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpR : p ≤ R) (hqR : q ≤ R)
    (hpq : |p-q| ≤ ζ^3) (hde : |d-e| ≤ ζ^3) :
    |p^2 / (2*d) - q^2 / (2*e)| ≤ 2 * R^2 * ζ := by
  have hd0 := hζ.trans_le hd
  have he0 := hζ.trans_le he
  have hdiff : |p^2 - q^2| ≤ ζ^3 * (2*R) := by
    rw [show p^2-q^2 = (p-q)*(p+q) by ring, abs_mul, abs_of_nonneg (add_nonneg hp hq)]
    exact mul_le_mul hpq (by linarith) (by linarith) (by positivity)
  have heq : p^2 / (2*d) - q^2 / (2*e) =
      (p^2-q^2) / (2*d) + q^2 * (e-d) / (2*d*e) := by
    field_simp [hd0.ne', he0.ne']
    ring
  have h₁ : |(p^2-q^2) / (2*d)| ≤ R * ζ^2 := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*d)]
    apply (div_le_iff₀ (by positivity : 0 < 2*d)).2
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(R*ζ^2) by positivity)
    nlinarith only [hdiff, hh]
  have h₂ : |q^2 * (e-d) / (2*d*e)| ≤ R^2 * ζ / 2 := by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2*d*e), abs_mul,
      abs_of_nonneg (sq_nonneg q), abs_sub_comm e d]
    apply (div_le_iff₀ (by positivity : 0 < 2*d*e)).2
    have hh : q^2 * |d-e| ≤ R^2 * ζ^3 := by gcongr
    have hprod : ζ^2 ≤ d*e := by simpa only [pow_two] using mul_le_mul hd he hζ.le hd0.le
    have hb := mul_le_mul_of_nonneg_left hprod (show 0 ≤ R^2*ζ by positivity)
    nlinarith only [hh, hb]
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ := mul_le_mul_of_nonneg_left hζ1 (show 0 ≤ R*ζ by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hR (show 0 ≤ R*ζ by positivity)
  nlinarith only [h₃, h₄, show 0 ≤ R^2*ζ by positivity]

private theorem abs_gain_short {α β U ζ B r : ℝ}
    (hα : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : 0 ≤ U) (hζ : 0 < ζ) (hB : 1 ≤ B) (hr : 0 < r) (hr2 : r ≤ 2*ζ) :
    U * r ^ β * B ^ α ≤ 2 * U * B * ζ ^ β := by
  have hrp := Real.rpow_le_rpow hr.le hr2 hβ
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hζ.le] at hrp
  have h2 : (2 : ℝ) ^ β ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1
  have hBp : B ^ α ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB hα
  have he := hrp.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hζ.le β))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he hU) hBp
    (Real.rpow_nonneg (by linarith) α) (by positivity)).trans_eq (by ring)

/-- Compare two short landscape values given bounds on their gains, distances, and durations. -/
public theorem end_piece_difference {α β U ζ B R d e p q g g' : ℝ}
    (hα : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hU : 0 ≤ U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hd : ζ ≤ d) (hd2 : d ≤ 2*ζ) (he : ζ ≤ e) (he2 : e ≤ 2*ζ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpR : p ≤ R) (hqR : q ≤ R)
    (hpq : |p-q| ≤ ζ^3) (hde : |d-e| ≤ ζ^3)
    (hg : |g| ≤ U * d ^ β * B ^ α) (hg' : |g'| ≤ U * e ^ β * B ^ α) :
    |(g - p^2/(2*d)) - (g' - q^2/(2*e))| ≤
      (4 * U * B + 2 * R^2) * ζ ^ β := by
  have hk := abs_kinetic_sub p q d e ζ R hζ hζ1 hR hd he hp hq hpR hqR hpq hde
  have hg₁ := hg.trans (abs_gain_short hα hβ hβ1 hU hζ hB (hζ.trans_le hd) hd2)
  have hg₂ := hg'.trans (abs_gain_short hα hβ hβ1 hU hζ hB (hζ.trans_le he) he2)
  have hζp : ζ ≤ ζ ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hζ hζ1 hβ1
  have hkp := hk.trans (mul_le_mul_of_nonneg_left hζp (by positivity : 0 ≤ 2*R^2))
  rw [show (g-p^2/(2*d))-(g'-q^2/(2*e)) = (g-g')-(p^2/(2*d)-q^2/(2*e)) by ring]
  exact (abs_sub _ _).trans (by linarith only [abs_sub g g', hg₁, hg₂, hkp])

end KPZ.WindowProof

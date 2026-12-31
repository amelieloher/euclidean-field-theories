module

public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Linarith

/-! The momentum-level and stiffness comparisons of paper line 3417. -/

public noncomputable section

open MeasureTheory

namespace Phi44.Proofs.W2

/-- The level selected by a momentum on the rescaled unit annulus is bounded
by `log R / log b`. Only the lower edge `1 ≤ R |p|` is required. -/
theorem momentumLevel_le_log {b : ℕ} (hb : 1 < b) {R r : ℝ} (hR : 1 ≤ R)
    (hr : 1 ≤ R * r) : (momentumLevel b r : ℝ) ≤ Real.log R / Real.log b := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hR hb'
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hr₀ : 0 < r := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hR₀.le h
    linarith
  have hnmem : (b : ℝ)⁻¹ ≤ (b : ℝ) ^ n * r := by
    have h' : 1 ≤ (b : ℝ) ^ n * r * b := by
      calc
        1 ≤ R * r := hr
        _ ≤ (b : ℝ) ^ (n + 1) * r := (mul_lt_mul_of_pos_right hn' hr₀).le
        _ = _ := by rw [pow_succ]; ring
    rwa [inv_eq_one_div, div_le_iff₀ (zero_lt_one.trans hb')]
  have hmin : momentumLevel b r ≤ n := csInf_le' hnmem
  have hlog := Real.log_le_log (pow_pos (zero_lt_one.trans hb') _) hn
  rw [Real.log_pow] at hlog
  exact (by exact_mod_cast hmin : (momentumLevel b r : ℝ) ≤ n).trans
    ((le_div_iff₀ (Real.log_pos hb')).mpr hlog)

/-- The spectral excess is linear in the running coupling at the momentum
level. The two quadratic errors have independent constants. -/
theorem spectralExcess {gₘ νₘ νInf ω G K₁ K₂ : ℝ}
    (hg : 0 ≤ gₘ) (hνₘ : 0 < νₘ) (hνₘ' : νₘ ≤ 2) (hνInf : 0 < νInf)
    (hCov : |ω * G - νₘ⁻¹| ≤ K₁ * gₘ ^ 2)
    (hFlow : |(νInf - νₘ) / νInf - gₘ / (48 * Real.pi ^ 2)| ≤ K₂ * gₘ ^ 2)
    (hSmall₁ : K₁ * gₘ ≤ (48 * Real.pi ^ 2)⁻¹ / 8)
    (hSmall₂ : K₂ * gₘ ≤ (48 * Real.pi ^ 2)⁻¹ / 2) :
    gₘ / (384 * Real.pi ^ 2) ≤ ω * G - νInf⁻¹ := by
  let a := (48 * Real.pi ^ 2)⁻¹
  have h₁ := mul_le_mul_of_nonneg_right hSmall₁ hg
  have h₂ := mul_le_mul_of_nonneg_right hSmall₂ hg
  have hcov := (abs_le.mp hCov).1
  have hflow := (abs_le.mp hFlow).1
  have hra : a * gₘ / 2 ≤ (νInf - νₘ) / νInf := by
    rw [div_eq_mul_inv] at hflow
    change -(K₂ * gₘ ^ 2) ≤ (νInf - νₘ) / νInf - gₘ * a at hflow
    change K₂ * gₘ * gₘ ≤ a / 2 * gₘ at h₂
    linarith only [hflow, show K₂ * gₘ ^ 2 ≤ a * gₘ / 2 by simpa [pow_two, mul_assoc, div_mul_eq_mul_div] using h₂]
  have hid : νₘ * (νₘ⁻¹ - νInf⁻¹) = (νInf - νₘ) / νInf := by
    field_simp
  have hgap : 0 ≤ νₘ⁻¹ - νInf⁻¹ := by
    apply nonneg_of_mul_nonneg_right _ hνₘ
    rw [hid]
    exact le_trans (by positivity) hra
  have hbound := mul_le_mul_of_nonneg_right hνₘ' hgap
  rw [hid] at hbound
  have hmain : a * gₘ / 8 ≤ ω * G - νInf⁻¹ := by
    change K₁ * gₘ * gₘ ≤ a / 8 * gₘ at h₁
    have h₁' : K₁ * gₘ ^ 2 ≤ a * gₘ / 8 := by
      simpa [pow_two, mul_assoc, div_mul_eq_mul_div] using h₁
    linarith only [h₁', hcov, hra, hbound]
  convert hmain using 1
  dsimp only [a]
  ring

end Phi44.Proofs.W2

module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cost of the covariance change

The scalar bounds for Step 5 of Theorem C, paper lines 3356–3360.
-/

open Real

namespace Phi44.Proofs

/-- Conversion from the scale denominator in Proposition 9.5 to the momentum
denominator in Theorem C, uniformly for `0 < g ≤ 1`. -/
public theorem coupling_momentum_denominator {b : ℕ} (hb : 2 ≤ b) {g r : ℝ}
    (hg : 0 < g) (hg₁ : g ≤ 1) (hr : 0 < r) :
    g⁻¹ + log (2 + r⁻¹) ≤
      (1 + log (2 + b) + log b) * (g⁻¹ + momentumLevel b r) := by
  let m := momentumLevel b r
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb₁
  have hm : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ hb₁
  have hscale : (b : ℝ)⁻¹ ≤ (b : ℝ) ^ m * r := (momentumLevel_spec hb hr).1
  have hinv : r⁻¹ ≤ (b : ℝ) ^ m * b := by
    apply (inv_le_iff_one_le_mul₀ hr).2
    have h := mul_le_mul_of_nonneg_right hscale hb₀.le
    rw [inv_mul_cancel₀ hb₀.ne'] at h
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have hlog : log (2 + r⁻¹) ≤ log (2 + b) + (m : ℝ) * log b := by
    have hle : 2 + r⁻¹ ≤ (2 + (b : ℝ)) * (b : ℝ) ^ m := by linarith
    have h := log_le_log (by positivity : 0 < 2 + r⁻¹) hle
    rwa [log_mul (by positivity) (pow_ne_zero _ hb₀.ne'), log_pow] at h
  have hA := log_nonneg (show (1 : ℝ) ≤ 2 + b by linarith)
  have hB := log_nonneg hb₁
  have hgi : 1 ≤ g⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hg, one_mul]
    exact hg₁
  change _ ≤ (1 + log (2 + (b : ℝ)) + log b) * (g⁻¹ + (m : ℝ))
  have hA' := mul_le_mul_of_nonneg_left hgi hA
  have hB' := mul_nonneg hB (inv_nonneg.mpr hg.le)
  have hAm := mul_nonneg hA (Nat.cast_nonneg m)
  nlinarith only [hlog, hA', hB', hAm, Nat.cast_nonneg (α := ℝ) m]

private theorem inverse_gap {a b : ℝ} (ha : 3 / 4 ≤ a) (hb : 3 / 4 ≤ b) :
    |a⁻¹ - b⁻¹| = |b - a| / (a * b) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp, abs_div,
    abs_of_pos (mul_pos ha₀ hb₀)]

/-- The covariance and stiffness estimates imply the spectral mismatch bound
used at line 3360. The constant works for every scale and every `0 < g ≤ 1`. -/
public theorem coupling_spectral_gap {g C₁ C₂ ω G ν νInf γ : ℝ} {b m : ℕ} {r : ℝ}
    (hb : 2 ≤ b) (hg : 0 < g) (hg₁ : g ≤ 1) (hr : 0 < r)
    (hm : m = momentumLevel b r)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hν : 3 / 4 ≤ ν) (hνInf : 3 / 4 ≤ νInf)
    (hγ : 0 ≤ γ) (hγle : γ ≤ C₂ / (g⁻¹ + m))
    (hG : |ω * G - ν⁻¹| ≤ C₁ * γ ^ 2)
    (hflow : |(νInf - ν) / νInf - γ / (48 * π ^ 2)| ≤ C₂ * γ ^ 2) :
    |ω * G - νInf⁻¹| ≤
      ((C₁ + 2 * C₂) * C₂ + 2 / (48 * π ^ 2)) * C₂ *
        (1 + log (2 + b) + log b) / (g⁻¹ + log (2 + r⁻¹)) := by
  have hνpos : 0 < ν := by linarith
  have hνInfpos : 0 < νInf := by linarith
  have hd : 0 < g⁻¹ + (m : ℝ) := by positivity
  have hd' : 0 < g⁻¹ + log (2 + r⁻¹) :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (log_nonneg (by linarith [inv_nonneg.mpr hr.le]))
  have hgi : 1 ≤ g⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hg, one_mul]
    exact hg₁
  have hd₁ : 1 ≤ g⁻¹ + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hγC : γ ≤ C₂ := hγle.trans (div_le_self hC₂ hd₁)
  have hpart : 0 ≤ γ / (48 * π ^ 2) := by positivity
  have hrel : |(νInf - ν) / νInf| ≤ C₂ * γ ^ 2 + γ / (48 * π ^ 2) := by
    have h := abs_sub_le ((νInf - ν) / νInf) (γ / (48 * π ^ 2)) 0
    simp only [sub_zero, abs_of_nonneg hpart] at h
    exact h.trans (add_le_add hflow le_rfl)
  have habs : |ν⁻¹ - νInf⁻¹| ≤ 2 * (C₂ * γ ^ 2 + γ / (48 * π ^ 2)) := by
    have hνinv : ν⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hνpos).2 (by linarith)
    have hrw : |νInf - ν| / (ν * νInf) = |(νInf - ν) / νInf| * ν⁻¹ := by
      rw [abs_div, abs_of_pos hνInfpos]
      field_simp
    rw [inverse_gap hν hνInf, hrw, mul_comm 2]
    exact mul_le_mul hrel hνinv (inv_nonneg.mpr hνpos.le)
      (add_nonneg (mul_nonneg hC₂ (sq_nonneg γ)) hpart)
  let A := (C₁ + 2 * C₂) * C₂ + 2 / (48 * π ^ 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hγsq : γ ^ 2 ≤ C₂ * γ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hγC hγ
  have hgap : |ω * G - νInf⁻¹| ≤ A * γ := by
    have hsplit := abs_sub_le (ω * G) ν⁻¹ νInf⁻¹
    have hscaled := mul_le_mul_of_nonneg_left hγsq (show 0 ≤ C₁ + 2 * C₂ by positivity)
    dsimp only [A]
    have hcoeff : (2 / (48 * π ^ 2)) * γ = 2 * (γ / (48 * π ^ 2)) := by ring
    rw [add_mul, hcoeff]
    nlinarith only [hsplit, hG, habs, hscaled]
  have hdcomp := coupling_momentum_denominator hb hg hg₁ hr
  rw [← hm] at hdcomp
  calc
    _ ≤ A * γ := hgap
    _ ≤ A * (C₂ / (g⁻¹ + m)) := mul_le_mul_of_nonneg_left hγle hA
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hd hd']
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdcomp (mul_nonneg hA hC₂)

private theorem sqrt_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (√a - √b) ^ 2 ≤ (a - b) ^ 2 / b := by
  have hsa := sqrt_nonneg a
  have hsb := sqrt_pos.2 hb
  have hsum : b ≤ (√a + √b) ^ 2 := by
    nlinarith only [hsa, hsb, sq_sqrt hb.le, sq_nonneg (√a), mul_nonneg hsa hsb.le]
  apply (le_div_iff₀ hb).2
  calc
    _ ≤ (√a - √b) ^ 2 * (√a + √b) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (a - b) ^ 2 := by
      rw [← mul_pow, show (√a - √b) * (√a + √b) = (√a)^2 - (√b)^2 by ring,
        sq_sqrt ha, sq_sqrt hb.le]

/-- Pointwise squared error of the Fourier multiplier, as in line 3358. -/
public theorem coupling_multiplier_cost {ω G ν : ℝ} (hω : 0 < ω) (hG : 0 ≤ G) (hν : 0 < ν) :
    (√G - √((ν * ω)⁻¹)) ^ 2 ≤ (ν / ω) * (ω * G - ν⁻¹) ^ 2 := by
  calc
    _ ≤ (G - (ν * ω)⁻¹) ^ 2 / (ν * ω)⁻¹ := sqrt_gap hG (by positivity)
    _ = _ := by field_simp

end Phi44.Proofs

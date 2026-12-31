module

public import KPZ.Proofs.Sec11.Derivative.DiskLaplace
import KPZ.Proofs.Sec11.Derivative.DiskCover
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # From the Laplace sandwiches to a logarithmic error bound -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

private theorem scale_exp (a b : ℝ) :
    ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal (Real.exp (a + b)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The quenched mass sandwich controls the cost on a good event for the
envelope, the local errors, and the two removal comparisons. -/
public theorem cost_error_of_test_bounds {l : ℝ≥0∞}
    {A R e c L r κ V m Q : ℝ} {a q : Plane} {f : Plane → ℝ}
    (hA : 1 ≤ A) (hR : 0 < R) (he : 0 < e) (hc : 0 < c) (hL : 0 ≤ L)
    (hside : R * (L + ‖a‖ + (r + κ)) ≤ l.toReal)
    (hcentral : ∀ x ∈ Metric.ball a (r + κ), f x ≤ -m + e)
    (henv : ∀ x, f x ≤ V - c * ‖x‖ ^ 2)
    (hprobe : ∀ x ∈ Metric.ball q R⁻¹, -(m + 2 * e) ≤ f x)
    (harea : ENNReal.ofReal (R ^ 2) * volume (Metric.ball a (r + κ)) ≤
      ENNReal.ofReal (Real.exp (A * e)))
    (hgauss : ENNReal.ofReal (R ^ 2) *
      ENNReal.ofReal (∫ x : Plane, Real.exp (-(c / 2) * ‖x‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (A * e)))
    (hcut : V - c * L ^ 2 / 2 ≤ -Q)
    (hm : m ≤ Q) (hlarge : Real.log 3 ≤ A * e)
    (hconst : Real.exp (-(A * e)) ≤ Real.pi * Real.exp (-1 / 2))
    (hjump : 2 * Real.exp (-((R * κ) ^ 2) / 16) ≤ Real.exp (-(A * (m + 5 * e))) / 2)
    {D : ℝ≥0∞} (hD : 0 < D) (hDt : D ≠ ⊤)
    (hup : D ≤ ENNReal.ofReal (Real.exp (A * e)) *
        (ENNReal.ofReal (R ^ 2) * ∫⁻ x, (periodicDisk l R a (r + κ)).indicator 1 (R • x) *
          ENNReal.ofReal (Real.exp (A * f x))) +
        ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 16)))
    (hlo : (ENNReal.ofReal (R ^ 2) * ∫⁻ x, gaussian (R • q) (R • x) *
          ENNReal.ofReal (Real.exp (A * f x))) ≤
        ENNReal.ofReal (Real.exp (A * e)) *
          (D + ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 16)) +
            ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 2)))) :
    |(-Real.log D.toReal) / A - m| ≤ 5 * e := by
  let k := ENNReal.ofReal (Real.exp (A * e))
  let J := ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 16))
  let U := ENNReal.ofReal (Real.exp (-(A * (m - 3 * e))))
  let P := ENNReal.ofReal (Real.exp (-(A * (m + 4 * e))))
  let R₂ := ENNReal.ofReal (R ^ 2)
  have hAp := zero_lt_one.trans_le hA
  have hu₁ : k * (R₂ * (volume (Metric.ball a (r + κ)) *
      ENNReal.ofReal (Real.exp (A * (-m + e))))) ≤ U := by
    rw [← mul_assoc R₂]
    apply (mul_le_mul' le_rfl (mul_le_mul' harea le_rfl)).trans
    dsimp only [k, U]
    rw [scale_exp, scale_exp]
    apply le_of_eq
    congr 2
    ring
  have hu₂ : k * (R₂ * (ENNReal.ofReal (Real.exp (A * (V - c * L ^ 2 / 2))) *
      ENNReal.ofReal (∫ x : Plane, Real.exp (-(c / 2) * ‖x‖ ^ 2)))) ≤ U := by
    rw [mul_comm (ENNReal.ofReal (Real.exp (A * (V - c * L ^ 2 / 2)))) _, ← mul_assoc R₂]
    apply (mul_le_mul' le_rfl (mul_le_mul' hgauss le_rfl)).trans
    dsimp only [k, U]
    rw [scale_exp, scale_exp]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by have h := mul_le_mul_of_nonneg_left (hcut.trans (neg_le_neg hm)) hAp.le
          nlinarith only [h, mul_nonneg hAp.le he.le]))
  have hupper : D ≤ U + U + (J + J) := by
    apply hup.trans
    have hu := mul_le_mul' (le_rfl : k ≤ k)
      (disk_laplace_upper hR hA hc hL hside hcentral henv)
    rw [mul_add, mul_add] at hu
    exact add_le_add (hu.trans (add_le_add hu₁ hu₂)) le_self_add
  have hgaussJ : ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 2)) ≤ J :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (R * κ)]))
  have hlower : P ≤ D + (J + J) := by
    have hp : k * P ≤ ENNReal.ofReal (Real.pi * Real.exp (-1 / 2) *
        Real.exp (A * (-(m + 2 * e)))) := by
      dsimp only [k, P]
      rw [scale_exp]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_right hconst (Real.exp_pos (A * (-(m + 2 * e)))).le
      rw [← Real.exp_add] at hh
      convert hh using 1
      congr 1
      ring
    have hl := hp.trans ((disk_laplace_gaussian_lower hR hAp.le q f hprobe).trans hlo)
    have h' : k * P ≤ k * (D + (J + J)) :=
      hl.trans (mul_le_mul' le_rfl ((add_le_add le_rfl hgaussJ).trans_eq (add_assoc _ _ _)))
    have hh := mul_le_mul' (le_rfl : k⁻¹ ≤ k⁻¹) h'
    rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top, one_mul, one_mul] at hh
    exact hh
  have hJ : J + J ≤ ENNReal.ofReal (Real.exp (-(A * (m + 5 * e)))) / 2 := by
    dsimp only [J]
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hjump])
  exact disk_cost_bounds hAp he hlarge hD hDt le_rfl le_rfl hJ hupper hlower

end KPZ.DerivativeProof

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exponential integrability from the site moment bound

The site moments at paper lines 2491–2493 give the exponential moments
needed for the generator calculations at line 2629.
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs

private theorem exports_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n / Real.exp 1 : ℝ) ^ n ≤ n.factorial := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    refine (Real.le_sqrt (by norm_num) (by positivity)).mpr ?_
    have hpi := Real.pi_gt_three
    nlinarith
  exact (le_mul_of_one_le_left (by positivity) hs).trans (Stirling.le_factorial_stirling n)

private theorem exports_exp_series (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (Real.exp w) = ∑' n : ℕ, ENNReal.ofReal (w ^ n / n.factorial) := by
  have hs : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℝ)) (Real.exp w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]

/-- At each site, the moment bound gives an exponential moment of the square. -/
public theorem exports_site_square_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 < C)
    (h : ∀ s : ℝ, 2 ≤ s →
      (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((4 * C ^ 2 * Real.exp 1)⁻¹ * f x ^ 2)) ∂μ ≤ 2 := by
  let a := (4 * C ^ 2 * Real.exp 1)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hterm (n : ℕ) : ∫⁻ x, ENNReal.ofReal ((a * f x ^ 2) ^ n / n.factorial) ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    by_cases hn : n = 0
    · simp [hn]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hs : (0 : ℝ) < 2 * n := by positivity
    have hmoment := (ENNReal.rpow_inv_le_iff hs).mp (by simpa only [one_div] using h (2 * n) (by linarith))
    have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by norm_cast
    simp only [hcast, ENNReal.rpow_natCast] at hmoment
    have hm : (∫⁻ x, ENNReal.ofReal (f x ^ (2 * n)) ∂μ) ≤
        ENNReal.ofReal ((C ^ 2 * (2 * n)) ^ n) := by
      convert hmoment using 1
      · apply lintegral_congr
        intro x
        rw [pow_mul, ← sq_abs, ← pow_mul, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
      · rw [← ENNReal.ofReal_pow (by positivity), pow_mul, Nat.cast_mul, Nat.cast_ofNat,
          mul_pow C, Real.sq_sqrt hs.le]
    have hcalc : a ^ n / (n.factorial : ℝ) * (C ^ 2 * (2 * n)) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      have hfac := exports_factorial_lower n (Nat.one_le_iff_ne_zero.mpr hn)
      rw [div_mul_eq_mul_div, ← mul_pow]
      apply (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mpr
      calc
        (a * (C ^ 2 * (2 * n))) ^ n = (1 / 2 : ℝ) ^ n * (n / Real.exp 1) ^ n := by
          rw [← mul_pow]
          congr 1
          dsimp [a]
          field_simp
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
    have hmul (x : Ω) : ENNReal.ofReal ((a * f x ^ 2) ^ n / n.factorial) =
        ENNReal.ofReal (a ^ n / n.factorial) * ENNReal.ofReal (f x ^ (2 * n)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow, pow_mul]
      ring
    simp_rw [hmul]
    have hmeas : Measurable (fun x => ENNReal.ofReal (f x ^ (2 * n))) :=
      ENNReal.measurable_ofReal.comp (hf.pow_const _)
    rw [lintegral_const_mul _ hmeas]
    calc
      _ ≤ ENNReal.ofReal (a ^ n / n.factorial) * ENNReal.ofReal ((C ^ 2 * (2 * n)) ^ n) := by
        gcongr
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hcalc
  change (∫⁻ x, ENNReal.ofReal (Real.exp (a * f x ^ 2)) ∂μ) ≤ 2
  have hseries (x : Ω) := exports_exp_series (a * f x ^ 2) (by positivity)
  simp_rw [hseries]
  have hm (n : ℕ) : Measurable (fun x => ENNReal.ofReal ((a * f x ^ 2) ^ n / n.factorial)) := by
    fun_prop
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  have hsum : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) using 1
    norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq]
  norm_num

end Phi44.Proofs

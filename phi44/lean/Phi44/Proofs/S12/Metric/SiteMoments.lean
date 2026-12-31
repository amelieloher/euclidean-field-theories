module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential site moments from (S3)

The bound on all polynomial moments gives a Gaussian-square exponential
moment by summing the exponential series at a sufficiently small argument.
This provides the ordinary exponential moments used at paper lines 3945,
3980 and 4011.
-/

open Filter MeasureTheory Real
open scoped ENNReal

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem metric_exp_square {X : Ω → ℝ} (hX : Measurable X)
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 < C)
    (h : ∀ s : ℝ, 2 ≤ s →
      (∫⁻ ω, ‖X ω‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * √s)) :
    let a := (4 * C ^ 2 * exp 1)⁻¹
    (∫⁻ ω, ENNReal.ofReal (exp (a * (X ω) ^ 2)) ∂μ) ≤ 2 := by
  intro a
  have ha : 0 < a := by dsimp [a]; positivity
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((a * (X ω) ^ 2) ^ n / (n.factorial : ℝ))
  have hm (n : ℕ) : Measurable (F n) :=
    ((measurable_const.mul (hX.pow_const 2)).pow_const n |>.div_const _).ennreal_ofReal
  have hseries (ω : Ω) : ENNReal.ofReal (exp (a * (X ω) ^ 2)) = ∑' n, F n ω := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (a * (X ω) ^ 2)
    rw [Real.exp_eq_exp_ℝ, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun _ => by positivity) hs.summable]
  have hterm (n : ℕ) : (∫⁻ ω, F n ω ∂μ) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    by_cases hn : n = 0
    · subst n
      simp [F, measure_univ]
    have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hs : (2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ 2 * n by omega)
    have hb := h ((2 * n : ℕ) : ℝ) hs
    rw [one_div, ENNReal.rpow_inv_le_iff (by positivity)] at hb
    simp_rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity : 0 ≤ C * √(((2 * n : ℕ) : ℝ)))] at hb
    have he (ω : Ω) : F n ω =
        ENNReal.ofReal (a ^ n / (n.factorial : ℝ)) * ‖X ω‖ₑ ^ (2 * n) := by
      simp only [F, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ n / (n.factorial : ℝ))]
      congr 1
      rw [mul_pow, pow_mul, sq_abs]
      ring
    simp_rw [he]
    rw [lintegral_const_mul _ (hX.enorm.pow_const _)]
    refine (mul_le_mul_right hb _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    apply ENNReal.ofReal_le_ofReal
    have hfactor : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n
    have hpow : (C * √(((2 * n : ℕ) : ℝ))) ^ (2 * n) = (2 * C ^ 2 * n) ^ n := by
      rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      congr 1
      ring
    rw [hpow, show a ^ n / (n.factorial : ℝ) * (2 * C ^ 2 * n) ^ n =
        (a * (2 * C ^ 2)) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) by simp only [mul_pow]; ring]
    calc
      _ ≤ (a * (2 * C ^ 2)) ^ n * (exp 1) ^ n :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = _ := by
        rw [← mul_pow]
        congr 1
        dsimp [a]
        field_simp [hC.ne', (exp_pos (1 : ℝ)).ne']
        norm_num
  simp_rw [hseries]
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  exact (ENNReal.tsum_le_tsum hterm).trans_eq ENNReal.tsum_geometric_two

/-- Uniform integrability and a moment bound for an exponential of the
absolute field, for any fixed coefficient. -/
public theorem metric_site_exponential {X : Ω → ℝ} (hX : Measurable X)
    [IsProbabilityMeasure μ] {C t : ℝ} (hC : 0 < C)
    (h : ∀ s : ℝ, 2 ≤ s →
      (∫⁻ ω, ‖X ω‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * √s)) :
    Integrable (fun ω => exp (t * |X ω|)) μ ∧
      ∫ ω, exp (t * |X ω|) ∂μ ≤ 2 * exp (t ^ 2 * C ^ 2 * exp 1) := by
  let a := (4 * C ^ 2 * exp 1)⁻¹
  let B := exp (t ^ 2 * C ^ 2 * exp 1)
  have hsq := metric_exp_square hX hC h
  change (∫⁻ ω, ENNReal.ofReal (exp (a * (X ω) ^ 2)) ∂μ) ≤ 2 at hsq
  have ha : 0 < a := by dsimp [a]; positivity
  have hb (ω : Ω) : exp (t * |X ω|) ≤ B * exp (a * (X ω) ^ 2) := by
    dsimp [B]
    rw [← exp_add]
    apply exp_le_exp.mpr
    rw [show t ^ 2 * C ^ 2 * exp 1 = t ^ 2 / (4 * a) by
      dsimp [a]; field_simp [hC.ne', (exp_pos (1 : ℝ)).ne']]
    have hh : t * |X ω| - a * (X ω) ^ 2 ≤ t ^ 2 / (4 * a) := by
      apply (le_div_iff₀ (show 0 < 4 * a by positivity)).mpr
      rw [← sq_abs (X ω)]
      nlinarith only [sq_nonneg (2 * a * |X ω| - t)]
    linarith only [hh]
  have hInt : (∫⁻ ω, ENNReal.ofReal (exp (t * |X ω|)) ∂μ) ≤ ENNReal.ofReal (2 * B) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal B * ENNReal.ofReal (exp (a * (X ω) ^ 2)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by dsimp [B]; positivity)]
        exact ENNReal.ofReal_le_ofReal (hb ω)
      _ ≤ _ := by
        have hm : Measurable (fun ω => ENNReal.ofReal (exp (a * (X ω) ^ 2))) :=
          (continuous_exp.measurable.comp (measurable_const.mul (hX.pow_const 2))).ennreal_ofReal
        rw [lintegral_const_mul _ hm,
          mul_comm (2 : ℝ), ENNReal.ofReal_mul (by dsimp [B]; positivity), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hsq _
  have hm : Measurable (fun ω => exp (t * |X ω|)) :=
    continuous_exp.measurable.comp
      (measurable_const.mul (continuous_abs.measurable.comp hX))
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [Real.enorm_eq_ofReal (exp_nonneg _)] using hInt.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => exp_nonneg _)
      hm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hInt).trans_eq
      (ENNReal.toReal_ofReal (by dsimp [B]; positivity))

end Phi44.Proofs

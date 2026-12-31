module

public import KPZ.Proofs.Sec05.Comparison.ApproxTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale arithmetic for the continuous averaging argument

The normalized mass of centers is bounded by the sixth inverse power of
the time scale per position. The local contact estimate supplies twice
that exponent before summing over centers.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Comparison

public noncomputable def centerConstant (k : ℕ) : ℝ :=
  (4 * (volume (ball (0 : Plane) 1)).toReal / bumpMass) ^ k

public theorem centerConstant_nonneg (k : ℕ) : 0 ≤ centerConstant k := by
  dsimp [centerConstant]
  positivity [bumpMass_pos]

private theorem center_scaled {l : ℝ≥0∞} {k : ℕ} {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    centerMeasure l k (t⁻¹ + t ^ 2) univ ≤
      ENNReal.ofReal (productBumpMass k (t ^ 2) * (centerConstant k / t ^ (6 * k))) := by
  let V := (volume (ball (0 : Plane) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hv : ENNReal.ofReal V = volume (ball (0 : Plane) 1) :=
    ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht₁
  have hradius : t⁻¹ + t ^ 2 ≤ 2 * t⁻¹ := by linarith
  have htR : 0 ≤ t⁻¹ + t ^ 2 := by positivity
  calc
    _ ≤ (ENNReal.ofReal ((t⁻¹ + t ^ 2)^2) * volume (ball (0 : Plane) 1)) ^ k :=
      centerMeasure_mass htR
    _ ≤ ENNReal.ofReal (((2 * t⁻¹)^2 * V) ^ k) := by
      rw [← hv, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    _ = _ := by
      congr 1
      rw [productBumpMass, centerConstant, pow_mul t, ← div_pow, ← mul_pow]
      congr 1
      field_simp [ht.ne', bumpMass_pos.ne']
      ring

private theorem bump_error {k : ℕ} {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    k * (1 + k * (t⁻¹ + t ^ 2)) * t ^ 2 ≤ k * (1 + 2 * k) * Real.sqrt t := by
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht₁
  have hti : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht₁
  have hr : t⁻¹ + t ^ 2 ≤ 2 * t⁻¹ := by linarith
  have hroot : t ≤ Real.sqrt t := by
    calc
      t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left ht₁ ht.le])
  calc
    _ ≤ k * (t⁻¹ * (1 + 2 * k)) * t ^ 2 := by
      gcongr
      nlinarith only [hti, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)]
    _ = k * (1 + 2 * k) * t := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

/-- Combine the local square root estimate, the interpolation error, and the
two exceptional-event bounds. -/
public theorem comparison_scale_bound {k : ℕ} (hk : 1 ≤ k)
    {l : ℝ≥0∞} {u t KL KA KT KB : ℝ} (hu : 0 ≤ u) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hKL : 0 ≤ KL) (hKA : 0 ≤ KA) (hKT : 0 ≤ KT) (hKB : 0 ≤ KB)
    {S : ℝ≥0∞} :
    let m := ENNReal.ofReal (productBumpMass k (t ^ 2))
    let ρ := centerMeasure l k (t⁻¹ + t ^ 2)
    let e := k * (1 + k * (t⁻¹ + t ^ 2)) * t ^ 2
    m * S ≤ ENNReal.ofReal (KL * u * t ^ (12 * k)) * ρ univ +
      m * (ENNReal.ofReal e * ENNReal.ofReal (KA * u) +
        2 * ENNReal.ofReal (KT * u * t) + ENNReal.ofReal (KA * u) * ENNReal.ofReal (KB * t) ^ (1 / 2 : ℝ)) →
    S ≤ ENNReal.ofReal
      ((KL * centerConstant k + k * (1 + 2 * k) * KA + 2 * KT + KA * Real.sqrt KB) * u * Real.sqrt t) := by
  intro m ρ e hS
  have hm₀ := productBumpMass_pos k (sq_pos_of_pos ht)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hc := centerConstant_nonneg k
  have hroot : t ≤ Real.sqrt t := by
    calc
      t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left ht₁ ht.le])
  have ht6 : t ^ (6 * k) ≤ Real.sqrt t :=
    (pow_le_pow_of_le_one ht.le ht₁ (show 1 ≤ 6 * k by omega)).trans_eq (pow_one t) |>.trans hroot
  have hcenter : ENNReal.ofReal (KL * u * t ^ (12 * k)) * ρ univ ≤
      m * ENNReal.ofReal (KL * centerConstant k * u * Real.sqrt t) := by
    refine (mul_le_mul_of_nonneg_left (center_scaled (l := l) (k := k) ht ht₁) bot_le).trans ?_
    have heq : KL * u * t ^ (12 * k) *
        (productBumpMass k (t ^ 2) * (centerConstant k / t ^ (6 * k))) =
        productBumpMass k (t ^ 2) * (KL * centerConstant k * u * t ^ (6 * k)) := by
      rw [show 12 * k = 6 * k + 6 * k by omega, pow_add]
      field_simp [ht.ne']

    change _ ≤ ENNReal.ofReal (productBumpMass k (t ^ 2)) * _
    rw [← ENNReal.ofReal_mul (show 0 ≤ KL * u * t ^ (12 * k) by positivity), heq,
      ENNReal.ofReal_mul hm₀.le]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by gcongr)) bot_le
  have herr : ENNReal.ofReal e * ENNReal.ofReal (KA * u) ≤
      ENNReal.ofReal ((k * (1 + 2 * k) * KA) * u * Real.sqrt t) := by
    rw [← ENNReal.ofReal_mul he]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (k * (1 + 2 * k) * Real.sqrt t) * (KA * u) :=
        mul_le_mul_of_nonneg_right (bump_error (k := k) ht ht₁) (by positivity)
      _ = _ := by ring
  have htail : 2 * ENNReal.ofReal (KT * u * t) ≤ ENNReal.ofReal ((2 * KT) * u * Real.sqrt t) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hroot (by positivity)
  have hbad : ENNReal.ofReal (KA * u) * ENNReal.ofReal (KB * t) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((KA * Real.sqrt KB) * u * Real.sqrt t) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2) (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hKB, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hm₀)
    ENNReal.ofReal_ne_top).mp
  refine hS.trans ((add_le_add hcenter (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add herr htail) hbad.le) bot_le)).trans_eq ?_)
  rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end KPZ.Comparison

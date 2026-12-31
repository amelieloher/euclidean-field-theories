module

public import KPZ.Proofs.Sec05.Designated.Caps
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Mixed moments of capped contact probabilities

Hölder's inequality in Step 3 of the proof of Proposition 5.10, in nonnegative
integral form.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Designated

/-- Two moment bounds of order \(k+1\) control a mixed moment of
degrees \(1,k\), with linear dependence on their common coefficient. -/
public theorem mixed_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    {k : ℕ} (hk : 0 < k) {B R w : ℝ≥0∞} {a : ℝ}
    (hx : (∫⁻ ω, X ω ^ (k + 1) ∂P) ≤ B * R ^ a)
    (hy : (∫⁻ ω, Y ω ^ (k + 1) ∂P) ≤ (B * R ^ a) * w ^ (a : ℝ)) :
    (∫⁻ ω, Y ω * X ω ^ k ∂P) ≤ B * R ^ a * w ^ (a / ((k : ℝ) + 1)) := by
  let s : ℝ := (k : ℝ) + 1
  let t : ℝ := s / k
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs : 1 < s := by dsimp only [s]; linarith
  have ht : 0 < t := div_pos (zero_lt_one.trans hs) hk₀
  have hst : s.HolderConjugate t := by
    apply (Real.holderConjugate_iff_eq_conjExponent hs).2
    have he : s - 1 = k := by dsimp only [s]; ring
    rw [he]
  have hpow (z : ℝ≥0∞) : (z ^ k) ^ t = z ^ (k + 1) := by
    rw [← ENNReal.rpow_natCast z k, ← ENNReal.rpow_mul]
    have he : (k : ℝ) * t = ((k + 1 : ℕ) : ℝ) := by
      unfold t s
      push_cast
      field_simp
    rw [he, ENNReal.rpow_natCast]
  have hpow' (z : ℝ≥0∞) : z ^ s = z ^ (k + 1) := by
    rw [← ENNReal.rpow_natCast]
    congr 1
    unfold s
    push_cast
    rfl
  have hb : (0 : ℝ) ≤ 1 / s := by positivity
  have hbt : (0 : ℝ) ≤ 1 / t := by positivity
  calc
    _ ≤ (∫⁻ ω, Y ω ^ s ∂P) ^ (1 / s) * (∫⁻ ω, (X ω ^ k) ^ t ∂P) ^ (1 / t) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq P hst hY.aemeasurable (hX.pow_const k).aemeasurable
    _ ≤ ((B * R ^ a) * w ^ a) ^ (1 / s) * (B * R ^ a) ^ (1 / t) := by
      simp_rw [hpow, hpow']
      exact mul_le_mul' (ENNReal.rpow_le_rpow hy hb) (ENNReal.rpow_le_rpow hx hbt)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hb, ← ENNReal.rpow_mul, mul_right_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ hb hbt]
      have he : 1 / s + 1 / t = 1 := by simpa only [one_div] using hst.inv_add_inv_eq_one
      rw [he, ENNReal.rpow_one, mul_one_div]

end KPZ.Designated

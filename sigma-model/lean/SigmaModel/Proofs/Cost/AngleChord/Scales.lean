module

public import SigmaModel.Proofs.Spin.Prediction.Scales

/-! Stiffness and degree-one amplitude estimates for L5005–L5018. -/

public section

namespace SigmaModel.CostAngleChord

open Real

theorem degree_one_exponent {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ spinNu n 1 ∧ spinNu n 1 ≤ 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold spinNu harmonicExponent
  push_cast
  constructor
  · exact div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (div_le_iff₀ (by linarith : 0 < (n : ℝ) - 2)).2
    nlinarith

/-- The degree-one amplitude is between the stiffness ratio and one. -/
theorem amplitude_bounds {n : ℕ} (hn : 3 ≤ n) {u v : ℝ} (hv : 0 < v)
    (hvu : v ≤ u) : v / u ≤ spinAmplitude n 1 u v ∧ spinAmplitude n 1 u v ≤ 1 := by
  have hu := hv.trans_le hvu
  have hr := div_nonneg hv.le hu.le
  have hr' : v / u ≤ 1 := (div_le_one₀ hu).2 hvu
  have he := degree_one_exponent hn
  unfold spinAmplitude
  constructor
  · calc
      v / u = (v / u) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_ge (div_pos hv hu) hr' he.2
  · exact rpow_le_one hr hr' he.1

/-- Amplitude differences cost at most the relative change of stiffness. -/
theorem amplitude_sub_le {n : ℕ} (hn : 3 ≤ n) {u v v' : ℝ}
    (hv' : 0 < v') (hvv' : v' ≤ v) (hvu : v ≤ u) :
    |spinAmplitude n 1 u v - spinAmplitude n 1 u v'| ≤ (v - v') / v := by
  have hv := hv'.trans_le hvv'
  have hu := hv.trans_le hvu
  have hA := amplitude_bounds hn hv hvu
  have hB := amplitude_bounds hn hv' hvv'
  have hmul : spinAmplitude n 1 u v' =
      spinAmplitude n 1 u v * spinAmplitude n 1 v v' := by
    unfold spinAmplitude
    rw [← mul_rpow (by positivity : 0 ≤ v / u) (by positivity : 0 ≤ v' / v)]
    congr 1
    field_simp
  rw [hmul, show spinAmplitude n 1 u v -
    spinAmplitude n 1 u v * spinAmplitude n 1 v v' =
    spinAmplitude n 1 u v * (1 - spinAmplitude n 1 v v') by ring,
    abs_of_nonneg (mul_nonneg ((div_nonneg hv.le hu.le).trans hA.1)
      (sub_nonneg.mpr hB.2))]
  calc
    _ ≤ 1 * (1 - spinAmplitude n 1 v v') :=
      mul_le_mul_of_nonneg_right hA.2 (sub_nonneg.mpr hB.2)
    _ ≤ (v - v') / v := by rw [sub_div, div_self hv.ne', one_mul]; linarith

end SigmaModel.CostAngleChord

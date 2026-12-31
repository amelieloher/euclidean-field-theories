module

public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Sec09a.SizeGrows.Scales

/-! Scale comparisons used by the dyadic cuts and the endpoint grid. -/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Boxes

/-- All scale constants depend only on the mollifier and the two-sided window. -/
public theorem scale_bounds (η : Mollifier) (Cw : ℝ) (hw₁ : 1 ≤ Cw) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ t : ℝ, 2 ≤ t →
      (1 + Real.log t)^2 ≤ D * twoEndedGrowthSize η d v P ξ t ∧
      growthRadius η d v P ξ t ≤ D * t ∧
      hatGrowthSize η d v P ξ t ≤ D * twoEndedGrowthSize η d v P ξ t ∧
      ∀ s : ℝ, 2 ≤ s → s ≤ t →
        twoEndedGrowthSize η d v P ξ s ≤
          D * (s / t) ^ δ * twoEndedGrowthSize η d v P ξ t := by
  obtain ⟨δ, c, C, hδ, _, hc, hC, hsize⟩ := sizeGrows η Cw hw₁
  obtain ⟨_, K, _, hK, hlin⟩ := SizeGrowsProof.hat_size_bounds η Cw hw₁
  let L := (1 + 1 / (δ/2))^2 * (2 : ℝ)^δ / c
  let D := 1 + C + Real.sqrt K + L
  have hL : 0 < L := by dsimp [L]; positivity
  have hD₁ : 1 ≤ D := by dsimp [D]; linarith only [hC, hL, Real.sqrt_nonneg K]
  have hDC : C ≤ D := by dsimp [D]; linarith only [hL, Real.sqrt_nonneg K]
  have hDL : L ≤ D := by dsimp [D]; linarith only [hC, Real.sqrt_nonneg K]
  have hDK : Real.sqrt K ≤ D := by dsimp [D]; linarith only [hC, hL]
  refine ⟨δ, D, hδ, hD₁, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t ht
  let A := twoEndedGrowthSize η d v P ξ t
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ht0 : 0 < t := by linarith
  have hA₂ : 1 ≤ twoEndedGrowthSize η d v P ξ 2 := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hlo := (hsize Ω P ξ hξ d v hw 2 t le_rfl ht).1
  have hp : c * (t/2)^δ ≤ A := hlo.trans ((div_le_iff₀ (zero_lt_one.trans_le hA₂)).mpr (by
    nlinarith only [mul_nonneg (zero_le_one.trans hA) (sub_nonneg.mpr hA₂)]))
  have hlog : (1 + Real.log t)^2 ≤ L * A := by
    have hpow : 1 ≤ t ^ (δ/2) := Real.one_le_rpow (by linarith) (by positivity)
    have hlog₀ : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have h := Real.log_le_rpow_div ht0.le (show 0 < δ/2 by positivity)
    have h' : 1 + Real.log t ≤ (1 + 1 / (δ/2)) * t ^ (δ/2) := by
      rw [add_mul, one_mul, one_div, inv_mul_eq_div]
      linarith only [h, hpow]
    refine (pow_le_pow_left₀ (by linarith only [hlog₀]) h' 2).trans ?_
    rw [mul_pow, ← Real.rpow_mul_natCast ht0.le, show δ/2 * ((2 : ℕ) : ℝ) = δ by push_cast; ring]
    have he : t^δ = (2 : ℝ)^δ * (t/2)^δ := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      ring_nf
    rw [he]
    dsimp [L]
    calc
      _ = ((1 + 1 / (δ/2))^2 * (2 : ℝ)^δ / c) * (c * (t/2)^δ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hhat : hatGrowthSize η d v P ξ t ≤ C * A := by
    simpa only [div_self ht0.ne', Real.one_rpow, mul_one] using (hsize Ω P ξ hξ d v hw t t ht le_rfl).2
  have hr : growthRadius η d v P ξ t ≤ D * t := by
    have hh : A ≤ K * t := (le_max_left ..).trans ((hlin Ω P ξ hξ d v hw).1 t ht)
    unfold growthRadius
    calc
      Real.sqrt (t*A) ≤ Real.sqrt (K * (t*t)) := by
        apply Real.sqrt_le_sqrt
        calc
          t * A ≤ t * (K * t) := mul_le_mul_of_nonneg_left hh ht0.le
          _ = K * (t * t) := by ring
      _ = Real.sqrt K * t := by rw [Real.sqrt_mul hK.le, ← pow_two, Real.sqrt_sq ht0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hDK ht0.le
  refine ⟨hlog.trans (mul_le_mul_of_nonneg_right hDL (zero_le_one.trans hA)), hr,
    hhat.trans (mul_le_mul_of_nonneg_right hDC (zero_le_one.trans hA)), ?_⟩
  intro s hs hst
  refine (le_max_left ..).trans ((hsize Ω P ξ hξ d v hw s t hs hst).2.trans ?_)
  rw [mul_right_comm D]
  gcongr

end KPZ.Boxes

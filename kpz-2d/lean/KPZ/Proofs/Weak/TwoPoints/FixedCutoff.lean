module

public import KPZ.Statements.Weak.TwoPointsSteps
import KPZ.Proofs.Weak.TwoPoints.FixedCutoff.Variation
import KPZ.Proofs.Weak.TwoPoints.Uniqueness
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate

/-!
# Paper 1, Remark 6.7, step 1: the coefficient of order one at fixed cutoff and side

`TwoPoints.FixedCutoff.Stmt`: `u⁻¹ (ν_v - p_1^{⊗2}) → A_1 = twoPointsTorusFirstOrder η d l` in
total variation as `v → 0⁺`, with `u = referenceCoupling η d v`.

By `variation_observation_sub_le`, `‖ν_v - p_1^{⊗2} - v A_1‖_TV ≤ K v^{3/2}` for `0 < v ≤ 1`, and
`|u/v - 1| ≤ C v` (`weakCouplingCoordinate`), so
`u⁻¹ (ν_v - p_1^{⊗2}) - A_1 = u⁻¹ (ν_v - p_1^{⊗2} - v A_1) + (v/u - 1) A_1` has total variation
at most `2 K √v + 2 C v ‖A_1‖_TV`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Weak

open TwoPoints.FixedCutoff Expansion

/-- The bound at fixed `v` after the change of units `v ↦ u`. -/
theorem TwoPoints.FixedCutoff.variation_scaled_le {ν F A : SignedMeasure (Fin 2 → Plane)}
    {u v K C T : ℝ} (hv : 0 < v) (hK : 0 ≤ K) (hC : 0 ≤ C) (hu : |u / v - 1| ≤ C * v)
    (hCv : C * v ≤ 1 / 2)
    (hX : weightedVariation 1 (ν - F - v • A) ≤ ENNReal.ofReal (K * v ^ (3 / 2 : ℝ)))
    (hT : weightedVariation 1 A = ENNReal.ofReal T) (hT0 : 0 ≤ T) :
    weightedVariation 1 (u⁻¹ • (ν - F) - A) ≤
      ENNReal.ofReal (2 * K * Real.sqrt v + 2 * C * v * T) := by
  have huv : 1 / 2 ≤ u / v := by linarith [(abs_le.1 hu).1]
  have hu2 : v / 2 ≤ u := by
    have := mul_le_mul_of_nonneg_right huv hv.le
    rwa [div_mul_cancel₀ _ hv.ne', one_div_mul_eq_div] at this
  have hu0 : 0 < u := (half_pos hv).trans_le hu2
  have hinv : |u⁻¹| ≤ 2 / v := by
    rw [abs_of_pos (inv_pos.2 hu0), ← inv_div]
    exact inv_anti₀ (half_pos hv) hu2
  have hvu : v / u ≤ 2 := by
    rw [div_le_iff₀ hu0]
    linarith
  have hc : |u⁻¹ * v - 1| ≤ 2 * C * v := by
    have e : u⁻¹ * v - 1 = -(u / v - 1) * (v / u) := by
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_of_pos (div_pos hv hu0)]
    calc |u / v - 1| * (v / u) ≤ C * v * 2 :=
          mul_le_mul hu hvu (div_pos hv hu0).le (by positivity)
      _ = 2 * C * v := by ring
  have hid : u⁻¹ • (ν - F) - A = u⁻¹ • (ν - F - v • A) + (u⁻¹ * v - 1) • A := by
    rw [smul_sub u⁻¹ (ν - F) (v • A), smul_smul, sub_smul (u⁻¹ * v) (1 : ℝ) A, one_smul]
    abel
  have hs := TwoPoints.FixedCutoff.rpow_three_halves hv.le
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hs0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have e1 : 2 / v * (K * v ^ (3 / 2 : ℝ)) = 2 * K * Real.sqrt v := by
    rw [hs, div_mul_eq_mul_div, div_eq_iff hv.ne']
    have : Real.sqrt v ^ 3 = Real.sqrt v * Real.sqrt v ^ 2 := by ring
    rw [this, hsv]
    ring
  calc weightedVariation 1 (u⁻¹ • (ν - F) - A)
      = weightedVariation 1 (u⁻¹ • (ν - F - v • A) + (u⁻¹ * v - 1) • A) := by rw [hid]
    _ ≤ weightedVariation 1 (u⁻¹ • (ν - F - v • A)) + weightedVariation 1 ((u⁻¹ * v - 1) • A) :=
        weightedVariation_add _ _ _
    _ = ENNReal.ofReal |u⁻¹| * weightedVariation 1 (ν - F - v • A) +
          ENNReal.ofReal |u⁻¹ * v - 1| * weightedVariation 1 A := by
        rw [weightedVariation_smul, weightedVariation_smul]
    _ ≤ ENNReal.ofReal (2 / v) * ENNReal.ofReal (K * v ^ (3 / 2 : ℝ)) +
          ENNReal.ofReal (2 * C * v) * ENNReal.ofReal T := by
        rw [hT]
        exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hinv) hX)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
    _ = ENNReal.ofReal (2 * K * Real.sqrt v + 2 * C * v * T) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), e1,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Paper 1, Remark 6.7, step 1: the coefficient of order one at fixed cutoff and side.** -/
public theorem twoPoints_fixedCutoff : TwoPoints.FixedCutoff.Stmt := by
  intro η Ω _ P _ l ξ hξ hl hlt d hd hd1 μ ν hμ hν
  obtain ⟨K, hK, hX⟩ := variation_observation_sub_le η hd hd1 hl hlt
  obtain ⟨u₀, -, -, inv, -, -, -, -, hwc⟩ := Foundations.weakCouplingCoordinate η
  obtain ⟨δ, C, hδ, hC, hδC⟩ := hwc d ⟨hd, hd1⟩
  set T := (weightedVariation 1 (twoPointsTorusFirstOrder η d l)).toReal with hTdef
  have hT : weightedVariation 1 (twoPointsTorusFirstOrder η d l) = ENNReal.ofReal T :=
    (ENNReal.ofReal_toReal (TwoPoints.weightedVariation_ne_top _)).symm
  have hε : 0 < min (min δ 1) (1 / (2 * C)) := lt_min (lt_min hδ one_pos) (by positivity)
  have hbound : ∀ᶠ v in 𝓝[>] (0 : ℝ), weightedVariation 1
      ((referenceCoupling η d v)⁻¹ • (ν v - twoPointsTorusFree l) -
        twoPointsTorusFirstOrder η d l) ≤
      ENNReal.ofReal (2 * K * Real.sqrt v + 2 * C * v * T) := by
    filter_upwards [hμ, hν, Ioo_mem_nhdsGT hε] with v hμv hνv hvI
    obtain ⟨hv0, hvlt⟩ := hvI
    have hvδ : v ≤ δ := (hvlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    have hv1 : v ≤ 1 := (hvlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hvC : C * v ≤ 1 / 2 := by
      have h := (hvlt.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    exact variation_scaled_le hv0 hK hC.le (hδC v ⟨hv0, hvδ⟩).2 hvC
      (hX Ω P ξ hξ v hv0 hv1 (μ v) hμv (ν v) hνv) hT ENNReal.toReal_nonneg
  have hlim : Tendsto (fun v => ENNReal.ofReal (2 * K * Real.sqrt v + 2 * C * v * T))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun v : ℝ => 2 * K * Real.sqrt v + 2 * C * v * T := by fun_prop
    have h0 : Tendsto (fun v : ℝ => 2 * K * Real.sqrt v + 2 * C * v * T) (𝓝[>] 0) (𝓝 0) := by
      have := hc.tendsto 0
      simp only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) hbound

end KPZ.Weak

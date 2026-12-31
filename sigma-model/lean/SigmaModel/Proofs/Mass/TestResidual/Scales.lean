module

public import SigmaModel.Proofs.Cost.LiftOne.ScaleCore

/-! The stiffness-growth summation in MassTestResidualBound, L6336–L6340. -/

public section

namespace SigmaModel.MassTestResidual

/-- The geometric telescope is uniform in the remaining stiffness and the number of scales. -/
theorem scale_sum_bound (L : ℕ) (hL : 2 ≤ L) (K slope : ℝ) (hK : 0 < K)
    (hslope : 0 < slope) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (j : ℕ), 0 < β → 1 ≤ B j →
      (∀ i ≤ j, 0 < B i ∧ B i ≤ B j + slope * (j - i : ℕ)) →
      (∑ i ∈ Finset.range j,
        (Real.log 8)⁻¹ / (L : ℝ) ^ j * (L : ℝ) ^ (i + 1) * √(K * B i / β)) +
        √(K * B j / β) ≤ C * √(B j / β) := by
  obtain ⟨G, hG, hgeom⟩ := CostLiftOne.geometric_lag_sum 1
  have hlog : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let C := √K * (1 + (Real.log 8)⁻¹ * L * (1 + slope) * G)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro β B j hβ hBj hB
  let D := √(K * (B j / β))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hscale (i : ℕ) (hi : i ≤ j) :
      √(K * B i / β) ≤ D * (1 + slope) * (1 + (j - i : ℕ)) := by
    let r : ℝ := (j - i : ℕ)
    have hr : 0 ≤ r := by positivity
    have hB' : B i ≤ B j * (1 + slope * r) := by
      have hb := (hB i hi).2
      change B i ≤ B j + slope * r at hb
      nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hBj) (mul_nonneg hslope.le hr)]
    have hsq : 1 + slope * r ≤ ((1 + slope) * (1 + r)) ^ 2 := by
      have he : 1 + slope * r ≤ (1 + slope) * (1 + r) := by nlinarith
      have hf : 1 ≤ (1 + slope) * (1 + r) := he.trans' (by linarith [mul_nonneg hslope.le hr])
      nlinarith [mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ (1 + slope) * (1 + r) by positivity)]
    have hbound : K * B i / β ≤ (K * (B j / β)) * ((1 + slope) * (1 + r)) ^ 2 := by
      calc
        _ ≤ K * (B j * (1 + slope * r)) / β := by gcongr
        _ = (K * (B j / β)) * (1 + slope * r) := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ √((K * (B j / β)) * ((1 + slope) * (1 + r)) ^ 2) := Real.sqrt_le_sqrt hbound
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
                  simp only [D, r, mul_assoc]
  let P := (Real.log 8)⁻¹ / (L : ℝ) ^ j * L * D * (1 + slope)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hsum :
      (∑ i ∈ Finset.range j,
        (Real.log 8)⁻¹ / (L : ℝ) ^ j * (L : ℝ) ^ (i + 1) * √(K * B i / β))
      ≤ P * (G * (L : ℝ) ^ j) := by
    calc
      _ ≤ ∑ i ∈ Finset.range j, P * ((L : ℝ) ^ i * (1 + (j - i : ℕ))) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := mul_le_mul_of_nonneg_left (hscale i (Finset.mem_range.mp hi).le)
          (show 0 ≤ (Real.log 8)⁻¹ / (L : ℝ) ^ j * (L : ℝ) ^ (i + 1) by positivity)
        refine h.trans_eq ?_
        dsimp [P]
        rw [pow_succ]
        ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hgeom L j hL) hP
  calc
    _ ≤ P * (G * (L : ℝ) ^ j) + D := by
      rw [show √(K * B j / β) = D by dsimp [D]; rw [mul_div_assoc]]
      exact add_le_add hsum le_rfl
    _ = C * √(B j / β) := by
      dsimp [P, C, D]
      rw [Real.sqrt_mul hK.le]
      have hp : (L : ℝ) ^ j ≠ 0 := by positivity
      field_simp
      ring

end SigmaModel.MassTestResidual

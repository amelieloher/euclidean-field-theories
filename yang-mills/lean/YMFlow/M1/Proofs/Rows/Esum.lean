module

public import YMFlow.M1.Proofs.Rows.Real
import YMFlow.Lib.Misc.Misc04

/-!
# The rows of `E` (Statement 5.6)

From the bound `Σ_{X ∋ e} exp(c d(X)/(log α)²) τ^j s_j(X) ≤ α^{-1-c}` (`j ≤ 6`) of the admissible data:
`Σ (1 + d(X))⁹ (s₁ + s₂) ≤ C α` and `Σ s_j ≤ C α²`.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Rows

theorem key_eq {E t τ : ℝ} (ht : t * τ = 1) (ht0 : 0 ≤ t) (j : ℕ) (x : ℝ≥0∞) :
    ENNReal.ofReal E * x = ENNReal.ofReal (t ^ j) * (ENNReal.ofReal (E * τ ^ j) * x) := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht0 _)]
  congr 2
  calc E = E * (t * τ) ^ j := by rw [ht]; simp
    _ = _ := by rw [mul_pow]; ring

theorem E_rows {ι : Type} (S : Finset ι) (d : ι → ℕ) (sD : ι → ℕ → ℝ≥0∞) {c α τ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hα : 3 ≤ α)
    (hτ : c ≤ τ * α ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log α) ^ 2)))
    (hE : ∀ j : ℕ, j ≤ 6 → ∑ X ∈ S, ENNReal.ofReal (Real.exp (c * (d X : ℝ) / Real.log α ^ 2) * τ ^ j) *
      sD X j ≤ ENNReal.ofReal (α ^ (-1 - c))) :
    (∑ X ∈ S, ENNReal.ofReal ((1 + (d X : ℝ)) ^ 9) * (sD X 1 + sD X 2) ≤
      ENNReal.ofReal (Econst c * α)) ∧
    ∀ j : ℕ, j ≤ 6 → ∑ X ∈ S, sD X j ≤ ENNReal.ofReal (Econst c * α ^ 2) := by
  obtain ⟨hR1, hR2⟩ := E_real hc hc1 hα hτ
  obtain ⟨hτ0, -⟩ := tau_lower hc hα hτ
  have ht0 : 0 ≤ τ⁻¹ := (inv_pos.2 hτ0).le
  have ht1 : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ0.ne'
  have hlam : 0 ≤ Real.log α := Real.log_nonneg (by linarith)
  have hexp : ∀ X : ι, 1 ≤ Real.exp (c * (d X : ℝ) / Real.log α ^ 2) := fun X =>
    Real.one_le_exp (by positivity)
  -- the sums with the weights removed
  have hsum : ∀ j : ℕ, j ≤ 6 → ∀ F : ι → ℝ≥0∞,
      (∀ X ∈ S, F X ≤ ENNReal.ofReal (τ⁻¹ ^ j) * (ENNReal.ofReal
        (Real.exp (c * (d X : ℝ) / Real.log α ^ 2) * τ ^ j) * sD X j)) →
      ∑ X ∈ S, F X ≤ ENNReal.ofReal (τ⁻¹ ^ j * α ^ (-1 - c)) := by
    intro j hj F hF
    refine (Finset.sum_le_sum hF).trans ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (pow_nonneg ht0 _)]
    exact mul_le_mul_right (hE j hj) _
  constructor
  · have hA : ∀ X ∈ S, ENNReal.ofReal ((1 + (d X : ℝ)) ^ 9) * (sD X 1 + sD X 2) ≤
        ENNReal.ofReal ((9).factorial * Real.exp (c / Real.log α ^ 2) / (c / Real.log α ^ 2) ^ 9) *
          (ENNReal.ofReal τ⁻¹ * (ENNReal.ofReal
              (Real.exp (c * (d X : ℝ) / Real.log α ^ 2) * τ ^ 1) * sD X 1) +
            ENNReal.ofReal (τ⁻¹ ^ 2) * (ENNReal.ofReal
              (Real.exp (c * (d X : ℝ) / Real.log α ^ 2) * τ ^ 2) * sD X 2)) := by
      intro X _
      have hu : 0 < c / Real.log α ^ 2 := by
        have : 1 < Real.log α :=
          lt_of_lt_of_le Lib.Misc.one_lt_log_three (Real.log_le_log (by norm_num) hα)
        positivity
      have h1 := one_add_pow_le hu (d X : ℝ) (Nat.cast_nonneg _) 9
      have h2 : Real.exp (c / Real.log α ^ 2 * (d X : ℝ)) =
          Real.exp (c * (d X : ℝ) / Real.log α ^ 2) := by congr 1; ring
      rw [h2] at h1
      calc ENNReal.ofReal ((1 + (d X : ℝ)) ^ 9) * (sD X 1 + sD X 2)
          ≤ ENNReal.ofReal (((9).factorial * Real.exp (c / Real.log α ^ 2) /
              (c / Real.log α ^ 2) ^ 9) * Real.exp (c * (d X : ℝ) / Real.log α ^ 2)) *
              (sD X 1 + sD X 2) := by gcongr
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc, mul_add]
          rw [key_eq (E := Real.exp (c * (d X : ℝ) / Real.log α ^ 2)) ht1 ht0 1,
            key_eq (E := Real.exp (c * (d X : ℝ) / Real.log α ^ 2)) ht1 ht0 2]
          simp only [pow_one]
    refine (Finset.sum_le_sum hA).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := hE 1 (by norm_num)
    have h2 := hE 2 (by norm_num)
    calc _ ≤ ENNReal.ofReal ((9).factorial * Real.exp (c / Real.log α ^ 2) /
          (c / Real.log α ^ 2) ^ 9) * (ENNReal.ofReal τ⁻¹ * ENNReal.ofReal (α ^ (-1 - c)) +
            ENNReal.ofReal (τ⁻¹ ^ 2) * ENNReal.ofReal (α ^ (-1 - c))) := by gcongr
      _ = ENNReal.ofReal ((9).factorial * Real.exp (c / Real.log α ^ 2) /
          (c / Real.log α ^ 2) ^ 9 * ((τ⁻¹ + τ⁻¹ ^ 2) * α ^ (-1 - c))) := by
        have hα0 : 0 ≤ α ^ (-1 - c) := Real.rpow_nonneg (by linarith) _
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [add_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact hR1)
  · intro j hj
    refine (hsum j hj (fun X => sD X j) fun X _ => ?_).trans
      (ENNReal.ofReal_le_ofReal (hR2 j hj))
    rw [← key_eq (E := Real.exp (c * (d X : ℝ) / Real.log α ^ 2)) ht1 ht0 j]
    exact le_mul_of_one_le_left bot_le (by simpa using hexp X)

end YMFlow.M1.Rows

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-!
# Summation of the bands for ScreenBallEnergy (L5804–L5808)

For a band of index (k), the enclosing radius grows linearly in (k), and its
energy obeys an exponential tail. The square root of this bound is summable.
-/

public section

namespace SigmaModel.ScreenBallEnergy

/-- A uniform upper bound for the sum of the square-root weights of the bands. -/
theorem band_sum_bound {c : ℝ} (hc : 0 < c) :
    ∃ T : ℝ, 0 < T ∧
      ∀ B : Finset ℕ, (∑ k ∈ B, ((k : ℝ) + 4) * Real.exp (-c / 2) ^ k) ≤ T := by
  let q := Real.exp (-c / 2)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq₀]
  have h₁ : Summable (fun k : ℕ => (k : ℝ) * q ^ k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have h₂ := (summable_geometric_of_lt_one hq₀ hq₁).mul_left (4 : ℝ)
  have hsum : Summable fun k : ℕ => ((k : ℝ) + 4) * q ^ k := by
    simpa only [add_mul] using h₁.add h₂
  have hnonneg (k : ℕ) : 0 ≤ ((k : ℝ) + 4) * q ^ k := by positivity
  refine ⟨1 + ∑' k : ℕ, ((k : ℝ) + 4) * q ^ k, ?_, fun B => ?_⟩
  · exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hnonneg)
  · exact (hsum.sum_le_tsum B fun k _ => hnonneg k).trans (le_add_of_nonneg_left zero_le_one)

theorem exp_band_sq (c : ℝ) (k : ℕ) :
    Real.exp (-c * k) = (Real.exp (-c / 2) ^ k) ^ 2 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Take the square root of the local energy bound and the enclosing-ball cost bound. -/
theorem scaled_sqrt_bound {h E M D q K R : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hq : 0 ≤ q) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (h_local : E ≤ D * q ^ 2 * M) (h_total : h ^ 2 * M ≤ K * R ^ 2) :
    h * √E ≤ √D * √K * R * q := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (h * √E) ^ 2 = h ^ 2 * E := by rw [mul_pow, Real.sq_sqrt hE]
    _ ≤ h ^ 2 * (D * q ^ 2 * M) := mul_le_mul_of_nonneg_left h_local (sq_nonneg _)
    _ = D * q ^ 2 * (h ^ 2 * M) := by ring
    _ ≤ D * q ^ 2 * (K * R ^ 2) := mul_le_mul_of_nonneg_left h_total (by positivity)
    _ = (√D * √K * R * q) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hK]
      ring

end SigmaModel.ScreenBallEnergy

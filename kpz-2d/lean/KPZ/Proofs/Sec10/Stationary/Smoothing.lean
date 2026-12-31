module

public import KPZ.Defs.Growth
public import KPZ.Defs.Heights
import KPZ.Proofs.Sec10.Stationary.Gaussian
import KPZ.Proofs.Sec10.Stationary.Normalize
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus

/-! Smoothing the stationary input without noise, Step 3 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory

namespace KPZ.StationaryProof

public theorem smoothing_increment_bound (h : Height) (hh : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    {A r X b : ℝ} (hA : 1 ≤ A) (hr : 0 < r) (hX : 0 ≤ X) (hb : 1 ≤ b)
    (hrA : (b - 1) * A ≤ r ^ 2) (y : Plane)
    (hbound : ∀ x, |smoothedHeight 1 h x - smoothedHeight 1 h y| ≤
      A * X * (1 + ‖x - y‖ / r) ^ (9 / 10 : ℝ)) :
    |smoothedHeight b h y - smoothedHeight 1 h y| ≤ 131072 * A * (1 + X) ^ 2 := by
  rcases hb.eq_or_lt with he | hb
  · rw [← he, sub_self, abs_zero]
    positivity
  have ht : 0 < b - 1 := sub_pos.2 hb
  let g (x : Plane) := smoothedHeight 1 h x - smoothedHeight 1 h y
  let f (x : Plane) := heatKernel (b - 1) (y - x) * Real.exp (g x)
  obtain ⟨_, hcont, _, hsg, _⟩ := Foundations.smoothedHeightCalculus h hh (b - 1) ht
  have hg : Measurable g :=
    ((Foundations.smoothedHeightCalculus h hh 1 one_pos).2.1.continuous.sub continuous_const).measurable
  have hg' (x : Plane) : |g x| ≤ A * (1 + X) * (1 + ‖y - x‖ / r) ^ (9 / 10 : ℝ) := by
    refine (hbound x).trans ?_
    rw [norm_sub_rev]
    gcongr
    linarith
  obtain ⟨hf, _, _, hlog⟩ := perturbed_heat_cutoff ht hr hA (by linarith : 1 ≤ 1 + X) hrA y g hg hg'
  have he (x : Plane) : heatKernel (b - 1) (y - x) * Real.exp (smoothedHeight 1 h x) =
      f x * Real.exp (smoothedHeight 1 h y) := by
    dsimp only [f, g]
    rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
  have hi : Integrable fun x => heatKernel (b - 1) (y - x) * Real.exp (smoothedHeight 1 h x) := by
    simp_rw [he]
    exact hf.mul_const _
  have hn := normalize_heat_log ht y (smoothedHeight 1 h y) (smoothedHeight 1 h) hi
  have hsemigroup := hsg 1 one_pos y
  rw [sub_add_cancel] at hsemigroup
  change Real.log (∫ x, heatKernel (b - 1) (y - x) * Real.exp (smoothedHeight 1 h x)) = _ at hsemigroup
  rw [hsemigroup] at hn
  change |Real.log (∫ x, f x)| ≤ _ at hlog
  rw [← hn]
  refine hlog.trans ?_
  have hbase : 1 ≤ 128 * (1 + X) := by linarith
  have hp : (128 * (1 + X)) ^ (10 / 11 : ℝ) ≤ 128 * (1 + X) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase
      (show (10 / 11 : ℝ) ≤ 1 by norm_num)
  calc
    _ ≤ 8 * A * (128 * (1 + X)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) (by positivity)
    _ = _ := by ring

end KPZ.StationaryProof

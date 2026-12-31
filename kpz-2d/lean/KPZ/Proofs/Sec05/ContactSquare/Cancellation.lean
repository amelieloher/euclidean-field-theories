module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cancellation in the two difference variables

At Step 2 of the proof of Proposition 5.13 the value at zero differences is constant in the
two difference variables. The integral of the product of the two signed
profiles against that constant vanishes.
-/

open MeasureTheory

namespace KPZ.ContactSquare

/-- After subtracting a constant, an integrable signed product with one vanishing
marginal integral is controlled by the oscillation on its support. -/
public theorem integral_two_difference_cancellation
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (hf₀ : (∫ x, f x ∂μ) = 0)
    {H : α × β → ℝ} (hH : Measurable H) {K ε : ℝ}
    (hosc : ∀ x y, f x ≠ 0 → g y ≠ 0 → |H (x, y) - K| ≤ ε) :
    Integrable (fun p => f p.1 * g p.2 * H p) (μ.prod ν) ∧
      |∫ p, f p.1 * g p.2 * H p ∂μ.prod ν| ≤
        ε * ((∫ x, |f x| ∂μ) * ∫ y, |g y| ∂ν) := by
  let F (p : α × β) := f p.1 * g p.2
  have hF : Integrable F (μ.prod ν) := hf.mul_prod hg
  have hFi : Integrable (fun p => |f p.1| * |g p.2|) (μ.prod ν) := hf.abs.mul_prod hg.abs
  have hK : Integrable (fun p => F p * K) (μ.prod ν) := hF.mul_const K
  have hJ : Integrable (fun p => ε * (|f p.1| * |g p.2|)) (μ.prod ν) := hFi.const_mul ε
  have hmon (p : α × β) : |F p * (H p - K)| ≤ ε * (|f p.1| * |g p.2|) := by
    rcases p with ⟨x, y⟩
    by_cases hfx : f x = 0
    · simp [F, hfx]
    by_cases hgy : g y = 0
    · simp [F, hgy]
    simp only [F, abs_mul]
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hosc x y hfx hgy) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hi : Integrable (fun p => F p * (H p - K)) (μ.prod ν) :=
    hJ.mono' (hF.aestronglyMeasurable.mul (hH.sub measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hmon p)
  have he (p : α × β) : F p * (H p - K) + F p * K = F p * H p := by ring
  have hi' : Integrable (fun p => F p * H p) (μ.prod ν) := by
    simp_rw [← he]
    exact hi.add hK
  refine ⟨hi', ?_⟩
  have hzero : (∫ p, F p * K ∂μ.prod ν) = 0 := by
    rw [integral_mul_const]
    unfold F
    rw [integral_prod_mul, hf₀, zero_mul, zero_mul]
  change |∫ p, F p * H p ∂μ.prod ν| ≤ _
  simp_rw [← he, integral_add hi hK, hzero, add_zero]
  calc
    _ ≤ ∫ p, |F p * (H p - K)| ∂μ.prod ν := abs_integral_le_integral_abs
    _ ≤ _ := by
      have hh := integral_mono hi.abs hJ hmon
      rw [← integral_prod_mul (fun x => |f x|) (fun y => |g y|), ← integral_const_mul]
      exact hh

end KPZ.ContactSquare

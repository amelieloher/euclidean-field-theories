module

public import KPZ.Proofs.Sec05.Gauss.ReferenceForm
public import KPZ.Proofs.Sec05.Gauss.DiskCoefficients
import KPZ.Proofs.Sec05.Gauss.GaussianMomentBounds

/-!
Applying the reference-form calculation to the residual and gradient
bounds of the disk product.
-/

open Filter MeasureTheory ProbabilityTheory Laplacian
open scoped ENNReal ContDiff RealInnerProductSpace

namespace KPZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauss_reference_point {x : E} {F : E} {M A t W a N : ℝ}
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (ht : 0 ≤ t) (hW : 0 ≤ W) (hN : 0 ≤ N)
    (hF : ‖F‖ ≤ a * M * t) (hA : |A| ≤ N * a + a ^ 2 * W) :
    |inner ℝ x F - A * M| ≤ ((N + 1) * a) * (M * (1 + ‖x‖) * (1 + t + W)) := by
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) x F).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg x))
  rw [Real.norm_eq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hA hM
  have hAM : |A * M| ≤ (N * a + a ^ 2 * W) * M := by rw [abs_mul, abs_of_nonneg hM]; exact h₂
  have HH := (abs_sub (inner ℝ x F) (A * M)).trans (add_le_add h₁ hAM)
  refine HH.trans ?_
  have h₂' : a ^ 2 ≤ a := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha₁)]
  have he : ‖x‖ * t + N + W ≤ (N + 1) * ((1 + ‖x‖) * (1 + t + W)) := by
    have H₀ : 0 ≤ ‖x‖ * W := by positivity
    have H₁ : 0 ≤ ‖x‖ * t := by positivity
    have H₂ := mul_nonneg hN (show 0 ≤ t + W + ‖x‖ + ‖x‖ * t + ‖x‖ * W by positivity)
    linarith only [H₀, H₁, H₂, ht, hW, hN, norm_nonneg x]
  calc
    ‖x‖ * (a * M * t) + (N * a + a ^ 2 * W) * M ≤
        ‖x‖ * (a * M * t) + (N * a + a * W) * M :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_right h₂' hW) _) hM) _
    _ = (a * M) * (‖x‖ * t + N + W) := by ring
    _ ≤ (a * M) * ((N + 1) * ((1 + ‖x‖) * (1 + t + W))) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg ha hM)
    _ = _ := by ring

/-- Step 4 with the pointwise disk residual and the quantitative Gaussian
moment used in its error term. -/
public theorem gauss_disk_reference {M A V t W : E → ℝ} {a N B H u : ℝ}
    (hH : 0 ≤ H) (_hB : 0 ≤ B) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hN : 0 ≤ N) (_hu : 0 ≤ u)
    (hM : ContDiff ℝ 2 M) (hA : Continuous A) (hV : Continuous V)
    (hM₀ : ∀ x, 1 ≤ M x) (hMb : ∀ x, ‖M x‖ ≤ H) (hVb : ∀ x, ‖V x‖ ≤ H)
    (hAb : ∀ x, ‖A x‖ ≤ H) (hDb : ∀ x, ‖gradient M x‖ ≤ H)
    (ht : ∀ x, 0 ≤ t x) (hW : ∀ x, 0 ≤ W x)
    (hF : ∀ x, ‖gradient M x‖ ≤ a * M x * t x)
    (hR : ∀ x, |A x| ≤ N * a + a ^ 2 * W x)
    (hEq : ∀ x, Δ M x + 2 * V x * M x = A x * M x)
    (hr : let R (x : E) := (M x - 1) * M x * (1 + ‖x‖) * (1 + t x + W x)
          Integrable R (stdGaussian E) ∧ (∫ x, R x ∂stdGaussian E) ≤ B * u) :
    -gaussOscillatorForm M A (gaussWave E) (gaussWave E) ≤
      2 * (∫ x, V x * M x ∂stdGaussian E) + ((N + 1) * a) * (B * u) := by
  let R (x : E) := (M x - 1) * M x * (1 + ‖x‖) * (1 + t x + W x)
  have he (x : E) : |inner ℝ x (gradient M x) - A x * M x| * (M x - 1) ≤
      ((N + 1) * a) * R x := by
    have H := gauss_reference_point (x := x) (zero_le_one.trans (hM₀ x)) ha ha₁ (ht x) (hW x) hN
      (hF x) (hR x)
    exact (mul_le_mul_of_nonneg_right H (sub_nonneg.mpr (hM₀ x))).trans_eq (by dsimp only [R]; ring)
  exact (gauss_reference_upper hH (by positivity) hM hA hV hMb hAb hVb hDb hM₀ hEq hr.1 he).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hr.2 (by positivity)) _)

end KPZ

module

public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.CorrectorLocalError
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Scale of the local corrector error

The boundary strip of width (gₘ²ℓⱼ) gives a profile gradient
of order (gₘℓⱼ)⁻¹. The local energy error therefore contains
the extra ratio r/ℓⱼ used in equation (5203).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Uniform arithmetic in the local corrector inequality of
line 5283. -/
public theorem local_profile_error_scale {L : ℕ} [NeZero L]
    (p : TorusSite L → ℝ) {a a' r s u : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hr : 0 ≤ r) (hs : 0 < s) (hu : 0 < u) (hu₁ : u ≤ 1) (hrs : r ≤ s)
    (hA : a' ≤ a / s) (hGrad : gradSqSites p ≤ 192 / (s * (u ^ 2 * s)))
    (hNorm : normSqSites p ≤ 1) :
    (a + r * a') * r * Real.sqrt (gradSqSites p) + 2 * r * a' * Real.sqrt (normSqSites p) ≤
      (30 * a / u) * (r / s) := by
  have hGr : Real.sqrt (gradSqSites p) ≤ 14 / (u * s) := by
    have h := Real.sqrt_le_sqrt hGrad
    refine h.trans ?_
    have he : 192 / (s * (u ^ 2 * s)) ≤ (14 / (u * s)) ^ 2 := by
      rw [div_pow, mul_pow, show s * (u ^ 2 * s) = u ^ 2 * s ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))
  have hN := (Real.sqrt_le_sqrt hNorm).trans_eq Real.sqrt_one
  have hA' : r * a' ≤ a := by
    calc
      _ ≤ s * a' := mul_le_mul_of_nonneg_right hrs ha'
      _ ≤ s * (a / s) := mul_le_mul_of_nonneg_left hA hs.le
      _ = a := by field_simp
  have hF : (a + r * a') * r * Real.sqrt (gradSqSites p) ≤
      (28 * a / u) * (r / s) := by
    calc
      _ ≤ (2 * a) * r * (14 / (u * s)) := by gcongr; linarith
      _ = _ := by ring
  have hS : 2 * r * a' * Real.sqrt (normSqSites p) ≤ (2 * a / u) * (r / s) := by
    calc
      _ ≤ 2 * r * (a / s) * 1 := by gcongr
      _ = (2 * a) * (r / s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_div_self (show (0 : ℝ) ≤ 2 * a by positivity) hu hu₁) (div_nonneg hr hs.le)
  have he : 28 * a / u * (r / s) + 2 * a / u * (r / s) = 30 * a / u * (r / s) := by ring
  exact (add_le_add hF hS).trans_eq he

/-- The squared norm of one block profile is controlled by the
square of its amplitude, using a probability spin law. -/
public theorem bounded_profile_norm {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
    [IsProbabilityMeasure μ] (θ : TorusField L → ℝ) (p : TorusSite L → ℝ)
    (hθ : Measurable θ) {a : ℝ} (_ha : 0 ≤ a) (hB : ∀ φ, |θ φ| ≤ a) :
    let V (φ : TorusField L) (x : TorusSite L) := ((θ φ * p x : ℝ) : ℂ)
    (∀ x, MemLp (fun φ => V φ x) 2 μ) ∧
      (sqNormField μ V).toReal ≤ a ^ 2 * normSqSites p := by
  intro V
  have hM (x : TorusSite L) : MemLp (fun φ => V φ x) 2 μ := by
    apply MemLp.of_bound
      ((Complex.continuous_ofReal.measurable.comp (hθ.mul_const (p x))).aestronglyMeasurable) (a * |p x|)
    exact ae_of_all _ fun φ => by
      change ‖((θ φ * p x : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB φ) (abs_nonneg _)
  refine ⟨hM, ?_⟩
  rw [← integral_normsq_field hM]
  have hi : Integrable (fun φ => ∑ x, ‖V φ x‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => OneForm.integrableNormSq (hM i)
  refine (integral_mono hi (integrable_const (a ^ 2 * normSqSites p)) fun φ => ?_).trans_eq (by simp)
  have hp : 0 ≤ normSqSites p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ x, ‖((θ φ * p x : ℝ) : ℂ)‖ ^ 2) ≤ a ^ 2 * normSqSites p
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right ((sq_abs (θ φ)).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (hB φ) _)) hp

end Phi44.Proofs.TwoGrad

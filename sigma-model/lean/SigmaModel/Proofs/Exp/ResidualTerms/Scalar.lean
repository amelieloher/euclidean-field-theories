module

public import SigmaModel.Proofs.Exp.ResidualTerms.Series
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The scalar-window residuals (paper L1616–L1619)

The extra covariance in the resolvent is retained in the integration estimate.
-/

public section

namespace SigmaModel.ResidualWalks

open MeasureTheory

variable {I J V : Type*} [DecidableEq I] [MeasurableSpace V] (μ : Measure V)

private theorem coefficient_integral (f : V → Finset I → ℝ) (P : Finset I)
    (hf : ∀ R, Integrable (fun v => f v R) μ) :
    coefficient (fun R => ∫ v, f v R ∂μ) P = ∫ v, coefficient (f v) P ∂μ := by
  unfold coefficient
  simp_rw [← integral_const_mul]
  rw [integral_finsetSum]
  exact fun R _ => (hf R).const_mul _

private theorem integrable_coefficient (f : V → Finset I → ℝ) (P : Finset I)
    (hf : ∀ R, Integrable (fun v => f v R) μ) :
    Integrable (fun v => coefficient (f v) P) μ := by
  unfold coefficient
  exact integrable_finsetSum _ fun R _ => (hf R).const_mul _

variable [Fintype I]

private theorem integrable_mass (q : ℝ) (f : V → Finset I → ℝ)
    (hf : ∀ R, Integrable (fun v => f v R) μ) :
    Integrable (fun v => mass q (f v)) μ := by
  unfold mass
  exact integrable_finsetSum _ fun P _ => ((integrable_coefficient μ f P hf).abs).const_mul _

theorem mass_integral (q : ℝ) (hq : 0 ≤ q) (f : V → Finset I → ℝ)
    (hf : ∀ R, Integrable (fun v => f v R) μ) :
    mass q (fun R => ∫ v, f v R ∂μ) ≤ ∫ v, mass q (f v) ∂μ := by
  unfold mass
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro P _
    rw [integral_const_mul, coefficient_integral μ f P hf]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := fun v => coefficient (f v) P) (μ := μ)
  · exact fun P _ => ((integrable_coefficient μ f P hf).abs).const_mul _

variable [Fintype J]

theorem RowBound.integral {q : ℝ} (hq : 0 ≤ q) (F : V → Finset I → Matrix J J ℝ)
    (b : V → ℝ) (hb : Integrable b μ)
    (hf : ∀ R i j, Integrable (fun v => F v R i j) μ)
    (hF : ∀ᵐ v ∂μ, RowBound q (F v) (b v)) :
    RowBound q (fun R i j => ∫ v, F v R i j ∂μ) (∫ v, b v ∂μ) := by
  intro i
  calc
    _ ≤ ∑ j, ∫ v, mass q (fun R => F v R i j) ∂μ :=
      Finset.sum_le_sum fun j _ => mass_integral μ q hq _ (fun R => hf R i j)
    _ = ∫ v, ∑ j, mass q (fun R => F v R i j) ∂μ := by
      rw [integral_finsetSum]
      exact fun j _ => integrable_mass μ q _ (fun R => hf R i j)
    _ ≤ _ := by
      apply integral_mono_ae
        (integrable_finsetSum _ fun j _ => integrable_mass μ q _ (fun R => hf R i j)) hb
      exact hF.mono fun v hv => hv i

end SigmaModel.ResidualWalks


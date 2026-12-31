module

public import SigmaModel.Proofs.Spin.Covariance.CenteredMoments
public import SigmaModel.Statements.Spin.Covariance
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Recombining the conditional covariance estimates

L3668–L3672 and L3704–L3715. The companion covariance and two
remainder covariances add to the covariance of the prediction tests.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

/-- Expected covariance of bounded vector tests is integrable as a function
of the conditioning variable. -/
theorem conditional_covariance_integrable {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] (π : Kernel X Y) [IsMarkovKernel π]
    (f g : Y → E) (A : ℝ) (hA : 0 ≤ A)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hb : ∀ y, ‖f y‖ ≤ A ∧ ‖g y‖ ≤ A) :
    Integrable (fun x => spinContractedCovariance (π x) f g) μ := by
  have hLp (h : Y → E) (hm : StronglyMeasurable h) (hb' : ∀ y, ‖h y‖ ≤ A) (x : X) :
      MemLp h 2 (π x) := MemLp.of_bound hm.aestronglyMeasurable A (ae_of_all _ hb')
  have hfi (x : X) := hLp f hf (fun y => (hb y).1) x
  have hgi (x : X) := hLp g hg (fun y => (hb y).2) x
  have he (x : X) := contracted_covariance_eq (π x) f g (hfi x) (hgi x)
  have hm : StronglyMeasurable (fun x => spinContractedCovariance (π x) f g) := by
    simp_rw [he]
    exact (hf.inner hg).integral_kernel.sub (hf.integral_kernel.inner hg.integral_kernel)
  have hnorm (x : X) : |spinContractedCovariance (π x) f g| ≤ A^2 := by
    have hf2 := (hfi x).integrable_norm_pow (by norm_num)
    have hg2 := (hgi x).integrable_norm_pow (by norm_num)
    have h₁ : (∫ y, ‖f y‖^2 ∂π x) ≤ A^2 := by
      refine (integral_mono ?_ (integrable_const _) fun y =>
        pow_le_pow_left₀ (norm_nonneg _) (hb y).1 2).trans_eq (by simp)
      simpa using hf2
    have h₂ : (∫ y, ‖g y‖^2 ∂π x) ≤ A^2 := by
      refine (integral_mono ?_ (integrable_const _) fun y =>
        pow_le_pow_left₀ (norm_nonneg _) (hb y).2 2).trans_eq (by simp)
      simpa using hg2
    refine (contracted_covariance_le (π x) f g (hfi x) (hgi x)).trans ?_
    have h₁' := Real.sqrt_le_sqrt h₁
    have h₂' := Real.sqrt_le_sqrt h₂
    rw [Real.sqrt_sq hA] at h₁' h₂'
    exact (mul_le_mul h₁' h₂' (Real.sqrt_nonneg _) hA).trans_eq (by ring)
  exact (integrable_const (A^2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x =>
    by simpa [Real.norm_eq_abs] using hnorm x)

/-- The three bounds in the proof of L3670 combine by bilinearity and
the triangle inequality, with the same Gaussian leading term. -/
theorem conditional_covariance_assemble {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (π : Kernel X Y) [IsMarkovKernel π]
    (f h F H : Y → E) (A : ℝ) (hA : 0 ≤ A)
    (hf : StronglyMeasurable f) (hh : StronglyMeasurable h)
    (hF : StronglyMeasurable F) (hH : StronglyMeasurable H)
    (hb : ∀ y, ‖f y‖ ≤ A ∧ ‖h y‖ ≤ A ∧ ‖F y‖ ≤ A ∧ ‖H y‖ ≤ A)
    (lead e₀ e₁ e₂ : ℝ)
    (h₀ : |(∫ x, spinContractedCovariance (π x) F H ∂μ) - lead| ≤ e₀)
    (h₁ : |∫ x, spinContractedCovariance (π x) (f-F) h ∂μ| ≤ e₁)
    (h₂ : |∫ x, spinContractedCovariance (π x) F (h-H) ∂μ| ≤ e₂) :
    |(∫ x, spinContractedCovariance (π x) f h ∂μ) - lead| ≤ e₀+e₁+e₂ := by
  have hi := conditional_covariance_integrable μ π f h A hA hf hh
    (fun y => ⟨(hb y).1,(hb y).2.1⟩)
  have hI := conditional_covariance_integrable μ π F H A hA hF hH
    (fun y => (hb y).2.2)
  have hD := conditional_covariance_integrable μ π (f-F) h (2*A) (by positivity)
    (hf.sub hF) hh (fun y => ⟨(norm_sub_le _ _).trans (by linarith [(hb y).1,(hb y).2.2.1]),
      by linarith [(hb y).2.1]⟩)
  have hE := conditional_covariance_integrable μ π F (h-H) (2*A) (by positivity)
    hF (hh.sub hH) (fun y => ⟨by linarith [(hb y).2.2.1],
      (norm_sub_le _ _).trans (by linarith [(hb y).2.1,(hb y).2.2.2])⟩)
  have hLp (g : Y → E) (hm : StronglyMeasurable g) (hb' : ∀ y, ‖g y‖ ≤ A) (x : X) :
      MemLp g 2 (π x) := MemLp.of_bound hm.aestronglyMeasurable A (ae_of_all _ hb')
  have he (x : X) := contracted_covariance_sub (π x) f h F H
    (hLp f hf (fun y => (hb y).1) x) (hLp h hh (fun y => (hb y).2.1) x)
    (hLp F hF (fun y => (hb y).2.2.1) x) (hLp H hH (fun y => (hb y).2.2.2) x)
  have hdiff : (∫ x, spinContractedCovariance (π x) f h ∂μ) -
      (∫ x, spinContractedCovariance (π x) F H ∂μ) =
      (∫ x, spinContractedCovariance (π x) (f-F) h ∂μ) +
        (∫ x, spinContractedCovariance (π x) F (h-H) ∂μ) := by
    rw [← integral_sub hi hI, ← integral_add hD hE]
    exact integral_congr_ae (ae_of_all _ he)
  let a := ∫ x, spinContractedCovariance (π x) f h ∂μ
  let b := ∫ x, spinContractedCovariance (π x) F H ∂μ
  change |a - lead| ≤ _
  rw [show a - lead = (b-lead) + (a-b) by ring, hdiff]
  refine (abs_add_le _ _).trans ?_
  have ht := abs_add_le (∫ x, spinContractedCovariance (π x) (f-F) h ∂μ)
    (∫ x, spinContractedCovariance (π x) F (h-H) ∂μ)
  change |b-lead| ≤ e₀ at h₀
  linarith

end SigmaModel.SpinCovarianceProof

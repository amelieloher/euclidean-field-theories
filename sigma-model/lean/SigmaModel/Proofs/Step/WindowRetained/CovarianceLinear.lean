module

public import SigmaModel.Proofs.Step.WindowRetained.CovarianceSum

/-! Finite bilinearity of Gaussian covariance for the origin and coefficient sums,
LowWindowRetainedBound, L2012–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Finset MeasureTheory

variable {Ω I J : Type} [MeasurableSpace Ω] (μ : Measure Ω)

theorem covariance_sum_right (S : Finset J) (f : Ω → ℝ) (g : J → Ω → ℝ)
    (hg : ∀ j ∈ S, Integrable (g j) μ)
    (hfg : ∀ j ∈ S, Integrable (fun z => f z*g j z) μ) :
    integralCovariance μ f (fun z => ∑ j ∈ S, g j z) =
      ∑ j ∈ S, integralCovariance μ f (g j) := by
  unfold integralCovariance
  simp_rw [mul_sum]
  rw [integral_finsetSum S hfg,integral_finsetSum S hg,mul_sum,← sum_sub_distrib]

theorem covariance_sum_left (S : Finset I) (f : I → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) μ)
    (hfg : ∀ i ∈ S, Integrable (fun z => f i z*g z) μ) :
    integralCovariance μ (fun z => ∑ i ∈ S, f i z) g =
      ∑ i ∈ S, integralCovariance μ (f i) g := by
  unfold integralCovariance
  simp_rw [sum_mul]
  rw [integral_finsetSum S hfg,integral_finsetSum S hf,sum_mul,← sum_sub_distrib]

theorem covariance_sum_both (S : Finset I) (U : Finset J) (f : I → Ω → ℝ)
    (g : J → Ω → ℝ) (hf : ∀ i ∈ S, Integrable (f i) μ)
    (hg : ∀ j ∈ U, Integrable (g j) μ)
    (hfg : ∀ i ∈ S, ∀ j ∈ U, Integrable (fun z => f i z*g j z) μ) :
    integralCovariance μ (fun z => ∑ i ∈ S, f i z) (fun z => ∑ j ∈ U, g j z) =
      ∑ i ∈ S, ∑ j ∈ U, integralCovariance μ (f i) (g j) := by
  have H (i : I) (hi : i ∈ S) : Integrable (fun z => f i z * ∑ j ∈ U, g j z) μ := by
    simp_rw [mul_sum]
    exact integrable_finsetSum U fun j hj => hfg i hi j hj
  rw [covariance_sum_left μ S f _ hf H]
  exact sum_congr rfl fun i hi => covariance_sum_right μ U (f i) g hg (hfg i hi)

end SigmaModel.WindowRetained

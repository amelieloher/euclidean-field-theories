module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Finite regrouping of the retained ordered covariance sum, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Finset MeasureTheory

variable {Ω A 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  (μ : Measure Ω)

/-- The covariance of two functions, using the integral convention of the logarithm. -/
@[expose] noncomputable def integralCovariance (F G : Ω → 𝕜) : 𝕜 :=
  (∫ z, F z * G z ∂μ) - (∫ z, F z ∂μ) * ∫ z, G z ∂μ

/-- A finite linear combination commutes with the mean. -/
theorem integral_weighted_sum (L : Finset A) (w : A → 𝕜) (F : A → Ω → 𝕜)
    (hF : ∀ a ∈ L, Integrable (F a) μ) :
    (∫ z, ∑ a ∈ L, w a * F a z ∂μ) = ∑ a ∈ L, w a * ∫ z, F a z ∂μ := by
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro a _
    exact integral_const_mul (w a) (F a)
  · exact fun a ha => (hF a ha).const_mul (w a)

/-- Finite weights may be collected into the two arguments of the covariance. -/
theorem integral_covariance_sum (L M : Finset A) (w v : A → 𝕜) (F : A → Ω → 𝕜)
    (hL : ∀ a ∈ L, Integrable (F a) μ) (hM : ∀ a ∈ M, Integrable (F a) μ)
    (hP : ∀ a ∈ L, ∀ b ∈ M, Integrable (fun z => F a z * F b z) μ) :
    integralCovariance μ (fun z => ∑ a ∈ L, w a * F a z)
        (fun z => ∑ b ∈ M, v b * F b z) =
      ∑ p ∈ L ×ˢ M, w p.1 * v p.2 * integralCovariance μ (F p.1) (F p.2) := by
  unfold integralCovariance
  rw [integral_weighted_sum μ L w F hL, integral_weighted_sum μ M v F hM]
  have he (z : Ω) :
      (∑ a ∈ L, w a * F a z) * (∑ b ∈ M, v b * F b z) =
        ∑ p ∈ L ×ˢ M, (w p.1 * v p.2) * (F p.1 z * F p.2 z) := by
    rw [Finset.sum_mul, Finset.sum_product]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  rw [integral_weighted_sum μ (L ×ˢ M) (fun p => w p.1 * v p.2)
    (fun p z => F p.1 z * F p.2 z)
    (fun p hp => hP _ (mem_product.mp hp).1 _ (mem_product.mp hp).2)]
  rw [Finset.sum_mul, Finset.sum_product, Finset.sum_product]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

end SigmaModel.WindowRetained

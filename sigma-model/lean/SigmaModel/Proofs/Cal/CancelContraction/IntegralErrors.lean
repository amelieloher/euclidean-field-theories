module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# First-moment bounds for integrated cutoff errors, P2:L4941 and P2:L4956
-/

public section

namespace SigmaModel.CalCancelContraction

open MeasureTheory

/-- Integrating pointwise estimates whose error terms are sums of local first
moments preserves the deterministic part and adds the summed first moments. -/
theorem norm_integral_le_local_errors {Ω X E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → E} (hF : Integrable F μ) (A : Finset X) (u v : X → Ω → ℝ)
    (hu : ∀ x ∈ A, Integrable (u x) μ) (hv : ∀ x ∈ A, Integrable (v x) μ)
    {D C₁ C₂ U V : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hU : ∀ x ∈ A, (∫ z, u x z ∂μ) ≤ U) (hV : ∀ x ∈ A, (∫ z, v x z ∂μ) ≤ V)
    (h : ∀ᵐ z ∂μ, ‖F z‖ ≤ D + C₁*(∑ x ∈ A, u x z) + C₂*(∑ x ∈ A, v x z)) :
    ‖∫ z, F z ∂μ‖ ≤ D + C₁*(A.card*U) + C₂*(A.card*V) := by
  have hu' := integrable_finsetSum A hu
  have hv' := integrable_finsetSum A hv
  have hconst : Integrable (fun _ : Ω => D) μ := integrable_const _
  refine (norm_integral_le_integral_norm F).trans
    ((integral_mono_ae hF.norm ((hconst.add (hu'.const_mul C₁)).add (hv'.const_mul C₂)) h).trans ?_)
  simp only [Pi.add_apply]
  have hi₁ := integral_add hconst (hu'.const_mul C₁)
  have hi₂ := integral_add (hconst.add (hu'.const_mul C₁)) (hv'.const_mul C₂)
  simp only [Pi.add_apply] at hi₂
  rw [hi₂, hi₁, integral_const, integral_const_mul,
    integral_const_mul, integral_finsetSum A hu, integral_finsetSum A hv]
  simp only [probReal_univ, one_smul]
  have h₁ : (∑ x ∈ A, ∫ z, u x z ∂μ) ≤ A.card*U :=
    (Finset.sum_le_sum hU).trans_eq (by simp)
  have h₂ : (∑ x ∈ A, ∫ z, v x z ∂μ) ≤ A.card*V :=
    (Finset.sum_le_sum hV).trans_eq (by simp)
  gcongr

end SigmaModel.CalCancelContraction

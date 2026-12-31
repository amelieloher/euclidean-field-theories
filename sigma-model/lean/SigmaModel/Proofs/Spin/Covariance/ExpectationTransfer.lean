module

public import SigmaModel.Proofs.Spin.Prediction.Defect
public import SigmaModel.Proofs.Tools.History.Jensen

/-!
# Transfer of a conditional scalar expectation

L3673–L3676. Applying the weak adjoint to the constant test controls
the difference of the true conditional expectation and its auxiliary
prediction by the integrated residual.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory

/-- The absolute residual of the divergence transfer bounds the integrated
conditional prediction error. -/
theorem conditional_expectation_transfer {S X : Type} [Fintype S] {n : ℕ}
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (π : Kernel X (Config S n)) [IsMarkovKernel π]
    (f : Config S n → ℝ) (Q : X → ℝ)
    (A : ℝ) (hf : StronglyMeasurable f)
    (hbound : ∀ q, |f q| ≤ A)
    (err : X × Config S n → ℝ) (he : Integrable err (μ ⊗ₘ π))
    (U : X × Config S n → S → Amb n)
    (hw : ∀ V, SpinWeakDivergence (π V) (fun q => U (V,q))
      (fun q => f q - Q V - err (V,q))) :
    Integrable (fun V => |(∫ q, f q ∂π V) - Q V|) μ ∧
      (∫ V, |(∫ q, f q ∂π V) - Q V| ∂μ) ≤ ∫ z, |err z| ∂(μ ⊗ₘ π) := by
  have hfi (V : X) : Integrable f (π V) :=
    (integrable_const A).mono' hf.aestronglyMeasurable (ae_of_all _ hbound)
  obtain ⟨hsec,hmean⟩ := Tools.compProd_integrable_mean μ π err he
  obtain ⟨hsecn,hmn⟩ := Tools.compProd_integrable_mean μ π (fun z => |err z|) he.abs
  have heq : (fun V => (∫ q, f q ∂π V) - Q V) =ᵐ[μ]
      fun V => ∫ q, err (V,q) ∂π V := by
    filter_upwards [hsec] with V hV
    have h := SpinPredictionBounds.conditional_difference (π V) f (fun q => err (V,q))
      (Q V) (fun q => U (V,q)) (hfi V) hV (hw V)
    rw [integral_sub (hfi V) (integrable_const _), integral_const, probReal_univ, one_smul] at h
    exact h
  have hdiff : Integrable (fun V => (∫ q, f q ∂π V) - Q V) μ := hmean.congr heq.symm
  refine ⟨hdiff.abs,?_⟩
  have hpoint : ∀ᵐ V ∂μ, |(∫ q, f q ∂π V) - Q V| ≤
      ∫ q, |err (V,q)| ∂π V := by
    filter_upwards [heq] with V hV
    rw [hV]
    exact abs_integral_le_integral_abs
  have h := integral_mono_ae hdiff.abs hmn hpoint
  rw [← Measure.integral_compProd he.abs] at h
  exact h

end SigmaModel.SpinCovarianceProof

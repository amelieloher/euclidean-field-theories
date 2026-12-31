module

public import YMFlow.M1.Statements.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart06

/-!
# Covariance: existence of the realization

A centred Gaussian Lie algebra valued field with the covariance `Γ(e,e')δ_{ab}` on `ℕ → ℝ`, and
independent copies of such fields on a finite product.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix

variable {N : ℕ}

/-- The field `X i (ω i)` on a product space is centred Gaussian with the same covariance. -/
theorem isCentredGaussianField_pi {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    {X : Ω i → Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (h : IsCentredGaussianField (μ i) X Γ) :
    IsCentredGaussianField (Measure.pi μ) (fun ω => X (ω i)) Γ := by
  refine ⟨h.1.comp (measurable_pi_apply i), fun l es => ⟨(h.2 l es).1, ?_⟩⟩
  have hm := Lib.Misc.measurable_coordVecC h.1 es
  have := (measurePreserving_eval μ i).map_eq
  calc (Measure.pi μ).map (fun ω => coordVec (X (ω i)) es)
      = ((Measure.pi μ).map (fun ω => ω i)).map (fun x => coordVec (X x) es) :=
        (Measure.map_map hm (measurable_pi_apply i)).symm
    _ = _ := by rw [this]; exact (h.2 l es).2

/-- Existence of the realization of `Z_m, …, Z_{m+j-1}`. -/
theorem realization_exists {j : ℕ} {Γ : Fin j → Kern} (hΓ : ∀ i, Lib.SUChart.KernPsd (Γ i)) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (Z : Fin j → Ω₀ → Field ℤ (Lie N)),
      IsProbabilityMeasure P ∧ IsIndepGaussianFamily P Z Γ := by
  choose X hX using fun i => Lib.SUChart.exists_lieField (N := N) (hΓ i)
  refine ⟨Fin j → ℕ → ℝ, inferInstance,
    Measure.pi fun _ : Fin j => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1,
    fun i ω => X i (ω i), inferInstance, ?_, fun i => isCentredGaussianField_pi _ i (hX i)⟩
  exact iIndepFun_pi (X := X) (fun i => (hX i).1.aemeasurable)

end YMFlow.M1.Covariance

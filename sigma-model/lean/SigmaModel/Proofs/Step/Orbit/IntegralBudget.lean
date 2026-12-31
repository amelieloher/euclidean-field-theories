module

public import SigmaModel.Proofs.Step.Orbit.ExceptionalIntegral
public import SigmaModel.Proofs.Step.Long.Integral

/-! Integrated short-orbit estimates, including the exceptional noise set (L1820–L1824,
L1866–L1868). -/

public section

namespace SigmaModel.Orbit

open MeasureTheory
open scoped Matrix

theorem integral_budget {I : Type} [Fintype I] [DecidableEq I]
    (cov : Matrix I I ℝ) (f : (I → ℝ) → ℝ) (t a b : ℝ) (ha : 0 ≤ a)
    (hf : Integrable f (Bg.gaussianCoords 0 cov))
    (hgood : ∀ z, ‖z‖ ≤ t → f z ≤ a)
    (hbad : (∫ z in {z : I → ℝ | t < ‖z‖}, f z ∂Bg.gaussianCoords 0 cov) ≤ b) :
    (∫ z, f z ∂Bg.gaussianCoords 0 cov) ≤ a + b := by
  let μ := Bg.gaussianCoords (0 : I → ℝ) cov
  let E := {z : I → ℝ | t < ‖z‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_norm.measurable
  have hgood' : (∫ z in Eᶜ, f z ∂μ) ≤ a := by
    have hc : Integrable (fun _ : I → ℝ => a) (μ.restrict Eᶜ) := integrable_const _
    calc
      _ ≤ ∫ _z in Eᶜ, a ∂μ := by
        apply setIntegral_mono_on hf.integrableOn hc hE.compl
        intro z hz
        exact hgood z (le_of_not_gt hz)
      _ = μ.real Eᶜ * a := by simp [measureReal_def]
      _ ≤ a := by
        refine mul_le_of_le_one_left ha ?_
        exact measureReal_le_one
  rw [← integral_add_compl hE hf]
  linarith

end SigmaModel.Orbit

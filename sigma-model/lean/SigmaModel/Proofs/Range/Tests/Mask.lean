module

public import SigmaModel.Statements.Range.Tests

/-! # RelaxTestMask, P2:L6477–6479
The gradient of a smooth test vanishes off its support.

-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SigmaModel

theorem RelaxTestMask.proof : RelaxTestMask.Stmt := by
  intro ι _ _ n μ A G hG X
  obtain ⟨F, hFA, _, _, _, _, hs⟩ := hG
  have hr : (formRestrict A X : Config ι n × ι → EuclideanSpace ℂ (Fin n)) =ᵐ[
      μ.prod Measure.count] (Prod.snd ⁻¹' (A : Set ι)).indicator X :=
    MemLp.coeFn_toLp _
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hs, hr] with z h1 h2
  rw [h2]
  by_cases h : z ∈ Prod.snd ⁻¹' (A : Set ι)
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, h1]
    have h3 : z.2 ∉ F.sites := fun h' => h (hFA h')
    have h4 : F.grad z.1 z.2 = 0 := by
      ext i
      simp [LocalFun.grad, LocalFun.ambGrad, h3]
    rw [h4]
    simp

end SigmaModel

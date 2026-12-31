module

public import SigmaModel.Statements.Prob.Disintegration
public import SigmaModel.Proofs.Prob.Disintegration.HahnEvent

/-! Proof of `ProbConditionalTV`, P2:L4733 and L4737–4743. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SigmaModel

private theorem conditional_tv {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (K L : Kernel A X) [IsMarkovKernel K] [IsMarkovKernel L] :
    ∃ s : Set (A × X), MeasurableSet s ∧
      ∀ a, K a {x | (a, x) ∈ s} - L a {x | (a, x) ∈ s} = Bg.tv (K a) (L a) := by
  let B := K + L
  let f := K.rnDeriv B
  let g := L.rnDeriv B
  have hf := Kernel.measurable_rnDeriv K B
  have hg := Kernel.measurable_rnDeriv L B
  let s : Set (A × X) := {p | g p.1 p.2 ≤ f p.1 p.2}
  refine ⟨s, measurableSet_le hg hf, fun a => ?_⟩
  have hK : K a ≤ B a := by
    rw [add_apply]
    exact Measure.le_add_right le_rfl
  have hL : L a ≤ B a := by
    rw [add_apply]
    exact Measure.le_add_left le_rfl
  have hfd : (B a).withDensity (f a) = K a := by
    rw [← Kernel.withDensity_apply B hf a]
    exact Kernel.withDensity_rnDeriv_eq hK.absolutelyContinuous
  have hgd : (B a).withDensity (g a) = L a := by
    rw [← Kernel.withDensity_apply B hg a]
    exact Kernel.withDensity_rnDeriv_eq hL.absolutelyContinuous
  have hmass : (B a).withDensity (f a) univ = (B a).withDensity (g a) univ := by
    rw [hfd, hgd, measure_univ, measure_univ]
  have hfin : (B a).withDensity (f a) univ ≠ ∞ := by rw [hfd]; exact measure_ne_top _ _
  have heq := ProbDisintegration.tv_withDensity_eq_hahn (B a)
    (Kernel.measurable_rnDeriv_right K B a) (Kernel.measurable_rnDeriv_right L B a)
    hmass hfin
  rw [hfd, hgd] at heq
  exact heq

theorem ProbConditionalTV.proof : ProbConditionalTV.Stmt := by
  intro A X _ _ _ K L _ _
  obtain ⟨s, hs, heq⟩ := conditional_tv K L
  refine ⟨?_, s, hs, heq⟩
  have hK := Kernel.measurable_kernel_prodMk_left (κ := K) hs
  have hL := Kernel.measurable_kernel_prodMk_left (κ := L) hs
  have he : (fun a => K a {x | (a, x) ∈ s} - L a {x | (a, x) ∈ s}) =
      (fun a => Bg.tv (K a) (L a)) := funext heq
  rw [← he]
  exact hK.sub hL

end SigmaModel

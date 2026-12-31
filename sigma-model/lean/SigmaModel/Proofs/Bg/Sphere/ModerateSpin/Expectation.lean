module

public import SigmaModel.Proofs.Bg.Sphere.ModerateSpin.Ratio

/-!
# ModerateExpectation

The normalized expectation used at L2740–L2760 is the mass-one case of
`ModerateRatio`.

-/

public section

open MeasureTheory

namespace SigmaModel.Bg

theorem ModerateExpectation.proof : ModerateExpectation.Stmt := by
  intro T O V W _ _ _ _ _ _ Ω _ b U μ hb hU p S F hp hF hS
  have havg := (ModerateRatio.proof Ω b U μ hb hU p S F (fun o t v hv => by
    obtain ⟨hn, hi, hm, hd, hf, hs⟩ := hp o t v hv
    exact ⟨hn, hi, hm ▸ one_pos, hd, hf, hs⟩) hF hS).1
  have heq o t : Set.EqOn (fun v => ∫ z, p o t v z • F o t v z ∂μ t)
      (fun v => (∫ z, p o t v z ∂μ t)⁻¹ • ∫ z, p o t v z • F o t v z ∂μ t) (U t) := by
    intro v hv
    simp [(hp o t v hv).2.2.1]
  refine ⟨fun o t => (havg.1 o t).congr (heq o t), fun r => ?_⟩
  obtain ⟨e, he⟩ := havg.2 r
  refine ⟨e, fun o => ?_⟩
  obtain ⟨C, hC, h⟩ := he o
  exact ⟨C, hC, fun t v hv => by
    rw [iteratedFDerivWithin_congr (heq o t) hv]
    exact h t v hv⟩

end SigmaModel.Bg

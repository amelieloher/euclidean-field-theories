module

public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# CondLawFubini
Integrate through an invariant Gibbs update and transport the fibre integral
along gluing (L4753, L5123–L5126, L5531–L5541).
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

theorem CondLawFubini.proof : CondLawFubini.Stmt := by
  intro n t w hn β μ _ Q hμ E _ _ _ F hF
  obtain ⟨K, hK, hKe⟩ := CondUpdateKernel.proof n t w hn β Q
  have hcomp : K ∘ₘ μ = μ := by
    change μ.bind (fun η => K η) = μ
    simpa only [hKe] using hμ
  have hFK : Integrable F (K ∘ₘ μ) := hcomp.symm ▸ hF
  have hFconst : Integrable F ((K ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  have hinner : Integrable (fun η => ∫ q, F q ∂K η) μ := by
    simpa only [Kernel.const_apply] using hFconst.integral_comp
  have heq : (∫ q, F q ∂μ) = ∫ η, ∫ q, F q ∂K η ∂μ := by
    simpa only [← Measure.comp_eq_comp_const_apply, hcomp, Kernel.const_apply] using
      Kernel.integral_comp hFconst
  have hfibre := Measure.ae_integrable_of_integrable_comp hFK
  have hm : ∀ η : Config (Site t w) n, Measurable (fun q => glue Q q η) :=
    fun η => (continuous_glue Q η).measurable
  have ha : ∀ᵐ η ∂μ, Integrable (fun q => F (glue Q q η)) (condLaw β Q η) ∧
      (∫ q, F q ∂K η) = ∫ q, F (glue Q q η) ∂condLaw β Q η := by
    filter_upwards [hfibre] with η hη
    rw [hKe, condUpdate] at hη ⊢
    exact ⟨(integrable_map_measure hη.aestronglyMeasurable (hm η).aemeasurable).mp hη,
      integral_map (hm η).aemeasurable hη.aestronglyMeasurable⟩
  exact ⟨ha.mono fun _ h => h.1, hinner.congr (ha.mono fun _ h => h.2),
    (integral_congr_ae (ha.mono fun _ h => h.2)).symm.trans heq.symm⟩

end SigmaModel.Bg

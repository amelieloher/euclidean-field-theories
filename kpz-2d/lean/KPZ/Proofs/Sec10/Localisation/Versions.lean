module

public import KPZ.Statements.Sec10.Localisation
public import KPZ.Proofs.Foundations.Measurability.Bridge

/-! # Changes of the reference kernel on null sets -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

theorem sampledLaw_congr_ae (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ)
    (s t : ℝ) (ν ν' : Kernel Ω (Plane × Plane))
    [IsSFiniteKernel (bridgeKernel s t ∘ₖ ν)] [IsSFiniteKernel (bridgeKernel s t ∘ₖ ν')]
    (h : ∀ᵐ ω ∂P, ν ω = ν' ω) :
    sampledLaw η d v P ξ I s t ν = sampledLaw η d v P ξ I s t ν' := by
  have hk : ∀ᵐ ω ∂P, (bridgeKernel s t ∘ₖ ν) ω = (bridgeKernel s t ∘ₖ ν') ω := by
    filter_upwards [h] with ω hω
    simp [Kernel.comp_apply, hω]
  have hc : P ⊗ₘ (bridgeKernel s t ∘ₖ ν) = P ⊗ₘ (bridgeKernel s t ∘ₖ ν') :=
    Measure.compProd_congr hk
  unfold sampledLaw
  rw [hc]
  refine withDensity_congr_ae ?_
  obtain ⟨S, hSm, hS, hPS⟩ : ∃ S, MeasurableSet S ∧ S ⊆ {ω | ν ω = ν' ω} ∧ P Sᶜ = 0 := by
    obtain ⟨T, hT, hTm, hPT⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    refine ⟨Tᶜ, hTm.compl, fun ω hω => ?_, by simpa using hPT⟩
    by_contra hne
    exact hω (hT hne)
  have hm : ∀ᵐ p ∂(P ⊗ₘ (bridgeKernel s t ∘ₖ ν')), p.1 ∈ S := by
    refine Measure.ae_compProd_of_ae_ae (measurable_fst hSm) ?_
    have : ∀ᵐ ω ∂P, ω ∈ S := by
      rw [ae_iff]; simpa [Set.compl_def] using hPS
    filter_upwards [this] with ω hω
    exact Filter.Eventually.of_forall fun _ => hω
  filter_upwards [hm] with p hp
  have : ν p.1 = ν' p.1 := hS hp
  simp only [mass, this]

end KPZ

module

public import KPZ.Statements.Sec10.Shared
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Congruence of the sampled law
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.Foundations

public theorem sampledLawCongrKernel : SampledLawCongrKernel.Stmt := by
  intro η d v l Ω _ P _ ξ I s t ν ν' hν hν' h
  have hk : ∀ᵐ ω ∂P, (bridgeKernel s t ∘ₖ ν) ω = (bridgeKernel s t ∘ₖ ν') ω := by
    filter_upwards [h] with ω hω
    simp only [Kernel.comp_apply, hω]
  unfold sampledLaw
  rw [Measure.compProd_congr hk]
  apply withDensity_congr_ae
  obtain ⟨T, hT, hTm, hPT⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hgood : ∀ᵐ ω ∂P, ω ∈ Tᶜ := by
    rw [ae_iff]
    simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hPT
  filter_upwards [Measure.ae_compProd_of_ae_fst (bridgeKernel s t ∘ₖ ν') hTm.compl hgood]
    with q hq
  have he : ν q.1 = ν' q.1 := by
    by_contra hn
    exact hq (hT hn)
  simp only [mass, he]

end KPZ.Foundations

module

public import SigmaModel.Statements.Range.Printed
import all SigmaModel.Proofs.Model.Heat.Semigroup
import SigmaModel.Proofs.Model.Closable.ModelClosable
import SigmaModel.Proofs.Point.Dissipation.Dissipation
import SigmaModel.Proofs.Range.Orbit.SpectralEnergy
import SigmaModel.Proofs.Range.Printed.OffSupport
import SigmaModel.Proofs.Range.Weight.HeatWeight

/-!
# `RangeWeightedDissipation.proof` (p.range.weight, P2:L6567–6586)

The premises of `RelaxHeatWeight` are the bound off the support (`RangePrinted.offSupport`), the total
dissipation (`RangeDissipation`) and the spectral energy bound (`RelaxSpectralEnergy`). The heat operator is
the exponential in every functional calculus of `ℒ`; that private lemma of the proof of `ModelHeatCalculus`
is used through `import all`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.RangePrinted

open Bg

/-- The gradient is closed for all the laws. -/
theorem closedGraph {n : ℕ} (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) :
    ForRangeLaws n β fun _ μ => Spectrum.IsClosedGraph (gradGraph μ) :=
  ⟨fun t w _ _ ht hw => (ModelClosable.proof.1 n hn β hβ).1 t w ht hw,
    fun t w _ _ Q η => (ModelClosable.proof.1 n hn β hβ).2 t w Q η,
    fun μ hμ => ModelClosable.proof.2 n hn β hβ μ hμ⟩

/-- p.range.weight for one law with closed gradient and the bound off the support. -/
private theorem holds {K : ℝ} (hK : 0 < K) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n t w : ℕ}
      (site : ι → Site t w) (μ : Measure (Config ι n)) (β : ℝ), 0 < β →
      Spectrum.IsClosedGraph (gradGraph μ) → OffSupport site μ β K →
      RangeWeightedDissipation.Holds site μ β c C := by
  obtain ⟨c, C, hc, hC, hw⟩ := RelaxHeatWeight.proof K hK
  refine ⟨c, C, hc, hC, ?_⟩
  intro ι _ _ _ n t w site μ β hβ hG hoff P hP g v hg hgβ hv hh A F U hF hs hU
  obtain ⟨D, hD, hdi, hde⟩ := RangeDissipation.proof ι n μ F hG
  have heq : ∀ τ : ℝ, 0 < τ → U τ = D τ := by
    intro τ hτ
    have h : WithLp.toLp 2 ((0 : FunL2 μ), U τ - D τ) ∈ gradGraph μ := by
      simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using
        (gradGraph μ).sub_mem (hU.2 τ hτ) (hD τ hτ)
    exact sub_eq_zero.mp (hG.single_valued _ h)
  have hE : (fun τ => ‖U τ‖ ^ 2) =ᵐ[volume.restrict (Set.Ioi 0)] (fun τ => ‖D τ‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [heq τ hτ]
  exact hw ι n μ β g v hβ hg hgβ hv hh _ F U hU (hoff A F hF U hU)
    ⟨hdi.congr hE.symm, by rw [integral_congr_ae hE]; exact hde⟩
    (RelaxSpectralEnergy.proof ι n μ P hP (heat_eq_calculus hP) g v hg hv hh F U hs hU)

end SigmaModel.RangePrinted

namespace SigmaModel

open RangePrinted

theorem RangeWeightedDissipation.proof : RangeWeightedDissipation.Stmt := by
  obtain ⟨K, hK, hoff⟩ := offSupport
  obtain ⟨c, C, hc, hC, h⟩ := holds hK
  refine ⟨c, C, hc, hC, fun n hn β hβ => ?_⟩
  have hG := closedGraph hn hβ
  have ho := hoff n hn β hβ
  exact ⟨fun t w _ _ ht hw => h _ _ β hβ (hG.1 t w ht hw) (ho.1 t w ht hw),
    fun t w ht hw Q η => h _ _ β hβ (hG.2.1 t w ht hw Q η) (ho.2.1 t w ht hw Q η),
    fun μ hμ => h _ _ β hβ (hG.2.2 μ hμ) (ho.2.2 μ hμ)⟩

end SigmaModel

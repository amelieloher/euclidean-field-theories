module

public import Phi44.Statements.S1314.Generator
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Statements.Foundations.P1b.Gradient
public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.TunedTori
import Phi44.Proofs.S1314.Generator.CriticalInclusion
import Phi44.Proofs.S1314.Generator.LaplaceResolvent
import Phi44.Proofs.S1314.Generator.Resolvent

/-! Lemma 13.2 of the pinned paper, lines 4485–4500. -/

open MeasureTheory Set

namespace Phi44.Proofs

open Generator

/-- The critical Langevin generator is the operator of the closed gradient form,
with the smooth local functions as a core. -/
public theorem criticalGenerator_of
    (h1 : Phi44.CriticalLangevinExists.Stmt)
    (h2 : Phi44.CriticalLangevinStationaryReversible.Stmt)
    (_h3 : Phi44.CriticalGradientClosable.Stmt)
    (_h4 : Phi44.CriticalDynamicsSupBound.Stmt)
    (h5 : Phi44.WalkBounds.Stmt)
    (h6 : Phi44.FlowExports.Stmt)
    (h7 : Phi44.TunedMass.Stmt)
    (h8 : Phi44.TunedTori.Stmt) : Phi44.CriticalGenerator.Stmt := by
  obtain ⟨g₁, hg₁, hexists⟩ := h1
  obtain ⟨g₂, hg₂, hstationary⟩ := h2
  obtain ⟨B, hB, hmoment⟩ := uniform_spin_L2 h6 h7 h8
  obtain ⟨g₃, hg₃, hmoment⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hmoment
  refine ⟨min (min g₁ g₂) g₃, lt_min (lt_min hg₁ hg₂) hg₃, fun g hg => ?_⟩
  have hg₁' : g ∈ Ioo 0 g₁ := ⟨hg.1, hg.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hg₂' : g ∈ Ioo 0 g₂ := ⟨hg.1, hg.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hg₃' : g ∈ Ioo 0 g₃ := ⟨hg.1, hg.2.trans_le (min_le_right _ _)⟩
  have hμ := (hexists g hg₁').1
  have hB' := hmoment hg₃'
  let : IsProbabilityMeasure (criticalLaw g) := hμ.isProbabilityMeasure_criticalLaw
  refine ⟨hμ, grad_resolvent (criticalLaw g), critical_cylinder_inclusion hg.1 hμ, ?_,
    critical_generator_core_density h5 hg.1 hμ hB.le hB'⟩
  intro Ω _ P _ ξ φ hφ F G s hs U hU
  have hstat := ((hstationary g hg₂').2 Ω P ξ φ hφ).1
  have hLaw (t : ℝ) (ht : 0 ≤ t) := stationary_marginal hstat hφ.initial_law ht
  have hc : ∀ᵐ w ∂P, ContinuousOn (fun t => φ t w) (Ici 0) :=
    hφ.continuous.mono fun w h => continuousOn_pi.2 h
  have hI := laplace_pairing_integrable hLaw hc F G s hs
  exact ⟨hI.1, hI.2, critical_laplace_resolvent h5 hg.1 hμ hB.le hB' hφ hstat F G s hs U hU⟩

end Phi44.Proofs

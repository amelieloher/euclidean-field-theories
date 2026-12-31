module

public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8a.Step
public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.FirstEnergyAdmissible
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S9.Flow.CoordinateExistence
import Phi44.Proofs.S9.Flow.RecursionBounds

/-!
# Proposition 9.5, the critical flow

Every tuned coordinate family has limits at fixed level. The recursion
and the asymptotic estimates hold for those limits.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Proposition 9.5, paper lines 2908–2974. -/
public theorem criticalFlow_of (h1 : Phi44.TunedTori.Stmt) (h2 : Phi44.TunedMass.Stmt)
    (h3 : Phi44.OneStep.Stmt) (h4 : Phi44.FlowCoefficients.Stmt)
    (h5 : Phi44.FittedEquation.Stmt) (_h6 : Phi44.FirstEnergyAdmissible.Stmt)
    (h7 : Phi44.BoundsAtEveryField.Stmt) (h8 : Phi44.FlowExports.Stmt)
    (h9 : Phi44.GaussianReference.Stmt) (h10 : Phi44.GaussianReference.alias.Stmt)
    (h11 : Phi44.ReferenceTotals.partRef.Stmt) (h12 : Phi44.LevelLawChain.Stmt)
    (_h13 : Phi44.FlowDomain.Stmt) : Phi44.CriticalFlow.Stmt := by
  have hc := criticalFlow_coordinateLimits h1 h2 h5 h7 h8 h9 h10 h11 h12
  have he := criticalFlow_flowEstimates h2 h3 h4
  unfold TunedSetup.Eventually at hc he
  unfold CriticalFlow.Stmt TunedSetup.Eventually
  filter_upwards [hc, he] with κ hc he
  filter_upwards [hc, he] with b hc he
  intro bpos ho
  filter_upwards [hc bpos ho, he bpos ho] with θ hc he
  intro Q Qpos hQ
  filter_upwards [hc Q Qpos hQ, he Q Qpos hQ] with Cbar hc he
  filter_upwards [hc, he] with K' hc he
  obtain ⟨c, hc₀, C, hC₀, he⟩ := he
  exact ⟨c, hc₀, C, hC₀, hc.and he⟩

end Phi44.Proofs

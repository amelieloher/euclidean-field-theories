module

public import Phi44.Statements.P1.SusceptibilityAsymptotics
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.Foundations.S1011.FreeState

/-!
# Domain of the susceptibility formula

Assemble the domain conditions of Proposition 1.1 from the critical-point
theorem and the local limits of the box Gibbs measures.
-/

open Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- The box Gibbs limits define the critical law, and the critical point
theorem identifies exactly where the susceptibility is finite. -/
public theorem chi_law_of (hcrit : CriticalPoint.Stmt) (hfree : FreeStateLaw.Stmt)
    (hnonneg : FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalLawWellDefined g ∧
        ∀ᶠ lam in 𝓝[>] criticalMass g, susceptibility g lam ≠ ⊤ := by
  obtain ⟨g₀, hg₀, _, _, _, _, hcritical⟩ := hcrit
  refine ⟨g₀, hg₀, ?_⟩
  intro g hg hsmall
  obtain ⟨hspec, hstate, _, _, _, _, hfinite, _⟩ := hcritical g hg hsmall
  refine ⟨⟨hspec, fun lam => (hfree g hg lam).2.1, hstate, ?_, hfinite⟩, ?_⟩
  · intro lam
    exact hnonneg g hg lam (freeState g lam) (hfree g hg lam).1 (hstate lam)
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact ((hfinite lam).2 hlam).ne

end Phi44.Proofs

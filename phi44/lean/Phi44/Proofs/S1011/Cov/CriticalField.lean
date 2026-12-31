module

public import Phi44.Defs.S1011.Domains
public import Phi44.Statements.S9.CriticalPoint

/-! The critical field and lattice Green function read by Theorem 10.1. -/

namespace Phi44.Proofs

open Filter
open scoped Topology

/-- Assemble the domain conditions for the two-point function from Theorem 9.4 and the
free-state laws at every mass. -/
public theorem covariance_criticalField_eventually (hcrit : CriticalPoint.Stmt)
    (hfree : FreeStateLaw.Stmt) (hnonneg : FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), CriticalFieldDefined g := by
  obtain ⟨g₀, hg₀, C, _, c, _, h⟩ := hcrit
  have hI : Set.Ioo 0 g₀ ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds hg₀)
  filter_upwards [hI] with g hg
  have ⟨_, _, hgreen, _, _, _, hχ, _⟩ := h g hg.1 hg.2.le
  exact
    { boxGibbs_isProbability := fun lam => (hfree g hg.1 lam).1
      freeState_tendsto := fun lam => (hfree g hg.1 lam).2.1
      isFreeState_atMass := fun lam => (hfree g hg.1 lam).2.2
      freeState_correlations_nonnegative := fun lam =>
        hnonneg g hg.1 lam (freeState g lam) (hfree g hg.1 lam).1 (hfree g hg.1 lam).2.2
      susceptibility_lt_top_iff := hχ
      integrableOn_inv_latticeSymbol := hgreen }

end Phi44.Proofs

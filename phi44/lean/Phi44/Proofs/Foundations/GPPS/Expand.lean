module

public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
import Phi44.Proofs.Foundations.GPPS.Expand.Lattice

/-! GPPS Proposition 3.1 and Remark 3.2, pp. 20–21. Equation (3.1) follows from
the integrated Taylor coefficients in (3.2). The lattice identification uses
phi44.tex, lines 76–79 and 2701–2703. -/

public section

namespace Phi44.Proofs

open GPPSExpand

/-- The finite-volume GPPS current expansion and its lattice specialization. -/
theorem gppsCurrentExpansion_of (h : Phi44.SpecificationIsProbability.Stmt) :
    Phi44.GPPSCurrentExpansion.Stmt := by
  intro g hg lam
  refine ⟨singleLaw_probability hg lam, integrable_single_pow hg lam, ?_, ?_, ?_, ?_⟩
  · intro V U ghost K A
    exact nonnegative_expansion hg lam ghost K A
  · intro U η hη
    exact ⟨h g hg lam 0 U η, specification_map_nonnegative hg lam U η hη⟩
  · intro V U J f A
    exact signed_expansion hg lam J f A
  · intro U η f
    exact ⟨h g hg lam f U η, specification_map_signed hg lam f U η⟩

end Phi44.Proofs

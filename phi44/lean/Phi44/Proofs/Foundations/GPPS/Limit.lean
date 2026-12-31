module

public import Phi44.Statements.Foundations.Fnd.GPPS.InfiniteVolume
public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.Foundations.GPPS.Limit.Assembly
import Phi44.Proofs.Foundations.GPPS.Limit.AdmissibleBlocks
import Phi44.Proofs.Foundations.GPPS.Limit.CylinderMixing
import Phi44.Proofs.Foundations.GPPS.Limit.Events
import Phi44.Proofs.Foundations.GPPS.Limit.PortSupport

/-! # The mixed plus/free current limit

GPPS Proposition 5.7, pp. 49–50. The plus spin law uses the constant exterior
from phi44.tex lines 2769–2781.
-/

open Filter MeasureTheory

namespace Phi44.Proofs

open GPPS GPPSLimit

public theorem gppsMixedCurrentLimit_of
    (h1 : GPPSCurrentExpansion.Stmt) (h2 : GibbsMoments.Stmt)
    (h3 : ExtremalMeasures.Stmt) (h4 : FKGContinuous.Stmt)
    (h5 : GriffithsGinibre.Stmt) (h6 : FreeStateExists.Stmt)
    (h7 : FreeStateIsTemperedGibbs.Stmt) : GPPSMixedCurrentLimit.Stmt := by
  intro g hg lam
  have _ := h7 g hg lam
  refine ⟨fun r => ((h1 g hg lam).2.2.2.2.2 (box r) (plusBoundary r) 0).1,
    fun γ hγ => plus_box_convergence h1 h2 h3 h4 hg lam hγ,
    currentEventsMeasurable, fun ρ hρ => ?_⟩
  refine ⟨mixed_current_limit_exists h1 h2 h3 h4 h6 hg lam hρ, fun P hP => ?_⟩
  obtain ⟨γ, hγ, _⟩ := (h3 g hg lam).2.1
  refine ⟨mixed_limit_mixing h1 h2 h3 h4 h5 h6 hg lam hγ hρ hP, ?_,
    mixed_limit_degree_lt_top h1 h2 h3 h4 h6 hg lam hρ hP⟩
  filter_upwards [mixed_limit_lattice_support hP, mixed_limit_active_tanglings hP,
    mixed_limit_admissible_blocks hρ hP, mixed_limit_even_lattice_degrees hP] with q hs ht hb he
  exact ⟨hs, ht, hb, he⟩

end Phi44.Proofs

module

public import Phi44.Statements.P1.WassersteinFreeField
public import Phi44.Statements.P1.GaussianCouplingBound
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.Foundations.P1.ContinuumGFF
import Phi44.Proofs.P1.W2.Domains
import Phi44.Proofs.P1.W2.Upper
import Phi44.Proofs.P1.W2.LowerBound

/-! Corollary 1.2, distance to the free field, paper lines 182–194. -/

public section

namespace Phi44.Proofs

/-- The upper and lower bounds on the quadratic Wasserstein distance,
with the domain and law existence assertions of Corollary 1.2. -/
theorem wassersteinFreeField_of (h1 : Phi44.GaussianCouplingBound.Stmt)
    (h2 : Phi44.CriticalCovariance.Stmt) (h3 : Phi44.CriticalFlow.Stmt)
    (h4 : Phi44.FlowStiffnessEq.Stmt) (h5 : Phi44.TunedFlowExists.Stmt)
    (h6 : Phi44.CriticalPoint.Stmt) (h7 : Phi44.ContinuumGFFSobolevExists.Stmt)
    (h8 : Phi44.RescaledFieldSobolevDual.Stmt)
    (h9 : Phi44.ContinuumObjectsWellDefinedOnCubes.Stmt) : Phi44.WassersteinFreeField.Stmt := by
  obtain ⟨gU, hgU, hU⟩ := W2.wassersteinFreeField_upper_uniform h1 h8 h3 h4 h5
  obtain ⟨gL, hgL, c, hc, hL⟩ := W2.wassersteinFreeField_lower_uniform h2 h3 h4 h5 h6 h8 h9
  refine ⟨min gU gL, lt_min hgU hgL, fun s hs hs' => ?_⟩
  obtain ⟨C, hC, hU⟩ := hU s hs hs'
  refine ⟨c, hc, C, hC, fun g hg hg' => ?_⟩
  obtain ⟨hw, hup⟩ := hU g hg (hg'.trans (min_le_left _ _))
  obtain ⟨R₀, hlo⟩ := hL s hs hs' g hg (hg'.trans (min_le_right _ _)) hw
  refine ⟨hw, R₀, fun a L O hL => ?_⟩
  obtain ⟨hdom, hres, P₀, hP₀, _⟩ := W2.readoutDomains h7 h8 h9 hw hs a L O hL
  exact ⟨hdom, hres, ⟨P₀, hP₀⟩, fun P hP => ⟨hup a L O hL P hP, hlo a L O hL P hP⟩⟩

end Phi44.Proofs

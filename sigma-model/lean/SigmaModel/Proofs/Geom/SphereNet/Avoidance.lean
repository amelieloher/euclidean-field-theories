module

public import SigmaModel.Proofs.Geom.SphereNet.Net
public import SigmaModel.Statements.Geom.Assembly
public import SigmaModel.Proofs.Bg.Sphere.Polar.Caps

/-!
# CubeBoundaryAvoidance, P2:L4598–4602

Apply the upper chord-ball estimate to the boundary net and its doubled balls.
-/

public section

namespace SigmaModel

theorem CubeBoundaryAvoidance.proof : CubeBoundaryAvoidance.Stmt := by
  apply cubeBoundaryAvoidance_of_net CubeBoundarySphereNet.proof
  intro n hn
  obtain ⟨_, C, _, hC, _, hu⟩ := Bg.SpherePolar.cap_bounds n (by omega)
  exact ⟨C, hC, hu⟩

end SigmaModel

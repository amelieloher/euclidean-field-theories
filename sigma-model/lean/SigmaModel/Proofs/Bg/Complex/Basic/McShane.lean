module

public import SigmaModel.Statements.Bg.Complex.McShane
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! Scalar Lipschitz extension (L2819–L2855, L6087, L6155). -/

public section

namespace SigmaModel.Bg

theorem McShane.proof : McShane.Stmt := by
  intro X ρ h0 hs ht S f K hK hf
  let : PseudoMetricSpace X := { dist := ρ, dist_self := h0, dist_comm := hs, dist_triangle := ht }
  have hLip : LipschitzOnWith K.toNNReal f S :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, Real.coe_toNNReal K hK]
      exact hf x hx y hy
  obtain ⟨g, h1, h2⟩ := hLip.extend_real
  refine ⟨g, fun x hx => (h2 hx).symm, fun x y => ?_⟩
  have := h1.dist_le_mul x y
  rwa [Real.dist_eq, Real.coe_toNNReal K hK] at this

end SigmaModel.Bg

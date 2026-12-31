module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-! Equivariance of shortest rotations used along the insertion path, P2:L3906 and L3997. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Bg

/-- A linear isometry intertwines the shortest-rotation formula. -/
theorem shortestRotation_intertwine {n : ℕ} (A : Amb n →ₗᵢ[ℝ] Amb n) (a b v : Amb n) :
    shortestRotation (A a) (A b) (A v) = A (shortestRotation a b v) := by
  simp only [Shortest.rotation_apply, inner_add_left, LinearIsometry.inner_map_map,
    map_add, map_sub, map_smul]

end SigmaModel.DelMicroscopicInsertion

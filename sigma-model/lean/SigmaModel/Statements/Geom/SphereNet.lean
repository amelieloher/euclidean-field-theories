module

public import SigmaModel.Defs.Spins

/-!
# b.sphere-net, P2:L4596–4602

The domain is the boundary of a rescaled cube in the sup norm. The sphere cap
bounds already have a proof in Bg.SpherePolar.cap_bounds.
-/

@[expose] public section

open scoped NNReal

namespace SigmaModel

/-- The image of a Lipschitz boundary map has covering number O(ε^(1-m)).
The centres can be taken on the image. -/
def CubeBoundarySphereNet.Stmt : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → m ≤ 3 → m < n →
    ∀ K : ℝ≥0, ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ f : Metric.sphere (0 : Fin m → ℝ) 1 → Sph n, LipschitzWith K f →
      ∃ (N : ℕ) (u : Fin N → Metric.sphere (0 : Fin m → ℝ) 1),
        (N : ℝ) * ε ^ (m - 1) ≤ C ∧
        ∀ v : Metric.sphere (0 : Fin m → ℝ) 1, ∃ i, dist (f v) (f (u i)) < ε

/-- The pole for the cone at P2:L4598–4602 can be kept at a uniform
positive distance from every antipodal boundary value. -/
def CubeBoundaryAvoidance.Stmt : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → m ≤ 3 → m < n →
    ∀ K : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ f : Metric.sphere (0 : Fin m → ℝ) 1 → Sph n, LipschitzWith K f →
      ∃ p : Sph n, ∀ u : Metric.sphere (0 : Fin m → ℝ) 1, ε < dist p (f u)

end SigmaModel

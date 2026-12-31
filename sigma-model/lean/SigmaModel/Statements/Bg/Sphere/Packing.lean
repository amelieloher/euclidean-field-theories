module

public import SigmaModel.Defs.Spins

/-!
# b.sphere-packing

l.loc.fill covers the image of the negative boundary map by at most (C_d/delta)
chord balls of radius (2delta) at L2842–2846. The ball count and small radius
supply the numerical premise below. The complement of the closed balls is open,
so the caller may select a point from its fixed dense sequence.
-/

@[expose] public section

namespace SigmaModel.Bg

/-- For ambient dimension at least three, separated points on a two-dimensional
sphere suffice. The positive constant (c) depends at most on (n), and is chosen
before the radius and number of centers. The empty cover is allowed. -/
def SpherePacking.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (r : ℝ), 0 < r → r ≤ 1 → (m : ℝ) * r ^ 2 < c →
      ∀ centers : Fin m → Sph n, ∃ p : Sph n, ∀ i, r < dist p (centers i)

end SigmaModel.Bg

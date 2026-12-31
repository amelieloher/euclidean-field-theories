module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Sphere.Harmonics

/-!
# u.model.harmonic-norm

The normalization in L458–L462 is legitimate, including at time zero in t.point
(L469–L482). Degree one is included and dimension two already suffices.
Use Bg.Harmonics.Stmt after identifying its first contraction with the contractions in
symTraceless by permutation.
-/

@[expose] public section

namespace SigmaModel

/-- The projected tensor has positive norm and the normalized tensor has norm one. -/
def HarmonicNorm.Stmt : Prop :=
  ∀ (n l : ℕ), 2 ≤ n → 1 ≤ l → ∀ q : Sph n,
    0 < ‖(symTraceless n l).starProjection (tensorPow l (q : Amb n))‖ ∧
    ‖harmonic l (q : Amb n)‖ = 1

end SigmaModel

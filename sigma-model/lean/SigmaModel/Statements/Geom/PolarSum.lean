module

public import SigmaModel.Statements.Bg.Kernels.LatticeLogSum

/-!
# b.tilt.polar, P2:L5455–5463

The correction from the reference symbol is multiplied by the entire polar
sum. The logarithmic coefficient must be exact, uniformly in L and the period.
-/

@[expose] public section

namespace SigmaModel

/-- The two-dimensional polar sum with a low-frequency cutoff. The constant
depends only on the fixed numerator bound, chosen before L. -/
def CutoffPolarSum.Stmt : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
  ∀ (L m : ℕ) [NeZero m], 1 ≤ L → 4 * L ≤ m →
    (∑ k ∈ Finset.univ.erase (0 : Bg.RectTorus m m),
      let r := ∑ μ, (Bg.torusMomentum k μ) ^ 2
      min 1 (A * (L : ℝ) ^ 2 * r) / r) / (m : ℝ) ^ 2 ≤
        Real.log L / (2 * Real.pi) + C

end SigmaModel

module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# b.lattice-log-sum

Users are `l.obs.trace/variance` (L919–L924, L3542, L7986) and the finite-volume Green
function (L2578–L2610). The centered momentum representatives are the square Fourier grid.
The zero mode is deleted, including when it is the only mode. The absolute error bound
is universal and independent of the side or the observation depth.
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- The centered inverse-square sum with its logarithmic coefficient. -/
def LatticeLogSum.Stmt : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m],
    |(∑ k ∈ Finset.univ.erase (0 : RectTorus m m),
        (∑ μ, (torusMomentum k μ) ^ 2)⁻¹) / (m : ℝ) ^ 2 -
      Real.log m / (2 * Real.pi)| ≤ C

/-- The bounded-aspect upper bound for the pinned Gaussian in `e.loc.pin/upper`
(L3159–L3167). The constant depends only on the aspect bound `R` from L3123.
Ellipticity of the precision at L788 reduces its eigenvalue sum to this momentum sum. -/
def RectangularLatticeLogSum.Stmt : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 < C ∧
    ∀ (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂],
      (m₁ : ℝ) ≤ R * m₂ → (m₂ : ℝ) ≤ R * m₁ →
      (∑ k ∈ Finset.univ.erase (0 : RectTorus m₁ m₂),
          (∑ μ, (torusMomentum k μ) ^ 2)⁻¹) / ((m₁ : ℝ) * m₂) ≤
        C * Real.log (2 * (min m₁ m₂ : ℕ))

end SigmaModel.Bg

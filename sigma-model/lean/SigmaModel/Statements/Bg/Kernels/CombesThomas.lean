module

public import SigmaModel.Statements.Bg.Kernels.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# b.combes-thomas

Users are `p.obs.scalar/covariance` (L863–L867, L6665–L6670) and
`l.obs.window/covariance` (L1164–L1193), and `l.count.incline/geometry` (L6665–L6670).
For prediction, coercivity comes from block Poincaré and entry decay comes from the strip
bounds and the finite block term. For windows, both are given and pass to principal submatrices.
Exponential ball sums come from the lattice geometry and persist under restriction.
The rate depends only on `C, δ, γ, κ`.

Port `Balaban.Green.combesThomas` and `ctRate` from balaban-lean,
`Balaban/Green/CombesThomas.lean` (repository `LICENSE`, Apache-2.0).
-/

@[expose] public section

open scoped BigOperators

namespace SigmaModel.Bg

/-- The rate in the finite coercive matrix resolvent estimate. -/
noncomputable def combesThomasRate (C δ γ κ : ℝ) : ℝ :=
  min (δ / 2) (γ / (2 * (4 * C * κ / δ + 1)))

/-- Exponential resolvent decay with one positive rate for every nonnegative spectral shift. -/
def CombesThomas.Stmt : Prop :=
  ∀ (C δ γ κ : ℝ), 0 ≤ C → 0 < δ → 0 < γ → 0 ≤ κ →
    0 < combesThomasRate C δ γ κ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι] (A : Matrix ι ι ℂ),
      (∀ x y, ‖A x y‖ ≤ C * Real.exp (-δ * dist x y)) →
      (∀ x : ι, ∑ y, Real.exp (-(δ / 4) * dist x y) ≤ κ) →
      IsKernelCoercive A γ →
      ∀ t : ℝ, 0 ≤ t →
        let B := A + (t : ℂ) • (1 : Matrix ι ι ℂ)
        IsUnit B ∧ ∀ x y,
          ‖B⁻¹ x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-combesThomasRate C δ γ κ * dist x y)

/-- The symmetric-part estimate used for the scale `1/L` at L2334–L2341.
Here the input is Hermitian. L2336 supplies the weighted second moment `M`, including the
block term. With inputs `a, γ, M` the rate is an explicit minimum of `a` and a constant
times `√γ`. It is independent of the period, the index type and the resolvent shift. -/
def SymmetricCombesThomas.Stmt : Prop :=
  ∀ (a γ M : ℝ), 0 < a → 0 < γ → 0 ≤ M →
    let c := min a (Real.sqrt (γ / (2 * (M + 1))))
    0 < c ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [PseudoMetricSpace ι]
        (A : Matrix ι ι ℂ), A.IsHermitian → IsKernelCoercive A γ →
        (∀ x : ι, ∑ y, dist x y ^ 2 * Real.exp (a * dist x y) * ‖A x y‖ ≤ M) →
        ∀ t : ℝ, 0 ≤ t →
          let B := A + (t : ℂ) • (1 : Matrix ι ι ℂ)
          IsUnit B ∧
            ∀ x y, ‖B⁻¹ x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-c * dist x y)

/-- The resolvent on an infinite index set with exponentially summable balls. Coercivity is asked on
finite subsets only. -/
def LatticeCombesThomas.Stmt : Prop :=
  ∀ (C δ γ κ : ℝ), 0 ≤ C → 0 < δ → 0 < γ → 0 ≤ κ →
    ∀ (ι : Type) [DecidableEq ι] [PseudoMetricSpace ι] (A : ι → ι → ℂ),
      (∀ x y, ‖A x y‖ ≤ C * Real.exp (-δ * dist x y)) →
      (∀ x : ι, Summable (fun y => Real.exp (-(δ / 4) * dist x y)) ∧
        (∑' y, Real.exp (-(δ / 4) * dist x y)) ≤ κ) →
      (∀ s : Finset ι, IsKernelCoercive (Matrix.of fun x y : s => A x y) γ) →
      ∀ t : ℝ, 0 ≤ t → ∃ G : ι → ι → ℂ,
        (∀ x y, ‖G x y‖ ≤ 2 * (γ + t)⁻¹ * Real.exp (-combesThomasRate C δ γ κ * dist x y)) ∧
        (∀ x z, Summable (fun y => ‖A x y * G y z‖) ∧
          (∑' y, A x y * G y z) + t * G x z = if x = z then 1 else 0) ∧
        (∀ x z, Summable (fun y => ‖G x y * A y z‖) ∧
          (∑' y, G x y * A y z) + t * G x z = if x = z then 1 else 0) ∧
        ((∀ ε : ℝ, 0 < ε → ∀ x : ι, Summable fun y => Real.exp (-ε * dist x y)) →
          ∀ (G' : ι → ι → ℂ) (M : ℝ), (∀ x y, ‖G' x y‖ ≤ M) →
            (∀ x z, (∑' y, A x y * G' y z) + t * G' x z = if x = z then 1 else 0) → G' = G)

end SigmaModel.Bg

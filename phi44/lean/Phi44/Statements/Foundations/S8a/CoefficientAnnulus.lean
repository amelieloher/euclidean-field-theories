module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# The lattice sum over an annulus that gives the two coefficients (paper line 2176)

A background statement: the display of Step 5 of the proof of Proposition 8.12 (`p.coef`), with the error uniform in both radii.
It is used there, with `R₁ = ℓ_m` and `R₂ = ℓ_{m'}`, to identify the limits of both coefficients.
-/

@[expose] public section

namespace Phi44

/-- **Background** (paper lines 2174–2178, Step 5 of the proof of Proposition 8.12). Not a numbered statement.

Paper: *The sphere `S³` has the area `2π²`, and the average of `y₁²/|y|²` over it is `1/4`, so
`∑_{R₁ ≤ |y| < R₂} y₁^{2(k-2)}/|y|^{2k} = (2π²/4^{k-2}) log(R₂/R₁) + O(1)`*, for `k ∈ {2, 3}`.

Lean form.
* The sum is over the sites `y ∈ ℤ⁴` with `R₁ ≤ |y| < R₂` (`siteNorm`, the Euclidean norm), written as a `tsum` of a function
  that vanishes outside the annulus. It has finitely many nonzero terms; its summability is a conclusion.
* `O(1)` is one absolute constant `C` for both `k` and all real radii `1 ≤ R₁ ≤ R₂`: the proof uses it with `R₁ = ℓ_m`,
  `R₂ = ℓ_{m'}` and lets `m' → ∞`. The paper does not write `R₁ ≥ 1`, but a lower bound on `R₁` is needed (for `R₁ → 0` the
  logarithm diverges and the sum does not), and `ℓ_m ≥ 1`. It also keeps `y = 0` out of the sum.
* The paper's first coordinate `y₁` is `y 0`; `2(k - 2)` is a natural subtraction with `k ≥ 2`. -/
def CoefficientAnnulus.Stmt : Prop :=
  ∃ C > (0 : ℝ), ∀ k ∈ ({2, 3} : Finset ℕ), ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → R₁ ≤ R₂ →
    let a := fun y : Site => if siteNorm y ∈ Set.Ico R₁ R₂ then (y 0 : ℝ) ^ (2 * (k - 2)) / siteNorm y ^ (2 * k) else 0
    Summable a ∧ |(∑' y : Site, a y) - 2 * Real.pi ^ 2 / (4 : ℝ) ^ (k - 2) * Real.log (R₂ / R₁)| ≤ C

end Phi44

module

public import Phi44.Defs.S7.Reference
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Background: the reference depends smoothly on the stiffness and the mass
-/

@[expose] public section

open scoped ContDiff

namespace Phi44

/-- **Background** (used for `∂_ν`, `∂_t` in `p.reference`, line 618, and later): for `ν, t > 0` the entries of `C_m(ν, t)`,
of `C_m(ν, t)⁻¹` and of `J_{i,m}` are smooth functions of `(ν, t)`. Not a numbered statement of the paper; proof: the matrices
are rational in `(ν, t)` with denominators that do not vanish on `ν, t > 0` (`ReferenceMatrices.posDef.Stmt`). -/
def ReferenceMatrices.contDiff.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b] (N : ℕ) [NeZero N] (m : ℕ),
    (∀ x y : TorusSite N,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => refCov b m N p.1 p.2 x y) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (refCov b m N p.1 p.2)⁻¹ x y) (Set.Ioi 0 ×ˢ Set.Ioi 0)) ∧
    ∀ i ≤ m, ∀ (x : TorusSite (b ^ (m - i) * N)) (y : TorusSite N),
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => condMean b i m N p.1 p.2 x y) (Set.Ioi 0 ×ˢ Set.Ioi 0)

end Phi44

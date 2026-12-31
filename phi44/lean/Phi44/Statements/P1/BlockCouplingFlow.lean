module

public import Phi44.Defs.P1.Block

/-!
# Theorem B (`t.four`, paper line 160): the coupling at scale `ℓ_m`
-/

@[expose] public section

open MeasureTheory Real

namespace Phi44

/-- **Theorem B** (`t.four`, paper `phi44.tex` line 160, *The coupling at scale `ℓ_m`*).

Paper (with line 148: "`ℓ_m = b^m`, where `b` is a sufficiently large odd integer, fixed from now on", and line 119): "For `g`
sufficiently small there is `m₀(g)` such that `g̃_m` is positive and strictly decreasing for `m ≥ m₀(g)`, and such that for
these `m`, `g̃_{m+1} = g̃_m − (9 log b/(8π²)) g̃_m² + O(g̃_m³)`. As `m → ∞`,
`g̃_m = 8π²/(9 log ℓ_m) + O_g(log log ℓ_m / log² ℓ_m)`."

Differences of form, with reasons.
* `b`: "a sufficiently large odd integer, fixed from now on" is `∃ b₀, ∀ b ≥ b₀ odd`; the
  statement holds for every admissible `b`, and every later choice may depend on `b`.
* `g̃_m` is `renormalizedCoupling g b m` (e.tildeg), with the shared `ν_∞ = stiffness g` and the critical law. The paper's
  `ν_∞` here is the limit of the flow stiffnesses `ν_m` (line 3764); that it is `stiffness g` is `Phi44.FlowStiffnessEq.Stmt`.
* The conclusion contains `BlockIntegralIsFinitePositive` (the integrals defining `I` exist and `I > 0`) and
  `CriticalObjectsWellDefined g` (the critical law exists, so the moments of `S_m` are its moments, and the limit defining
  `ν_∞` exists).
* The constant `C` of `O(g̃_m³)` depends on `b` but not on `g` (line 119, line 3812): it is chosen after `b`, before `g`.
  `m₀` depends on `g` (and `b`).
* "As `m → ∞`, … `O_g(…)`": there are `C_g` and `m₁` (depending on `g`, `b`) with the bound for `m ≥ m₁`; `log ℓ_m = log(b^m)`.
-/
def BlockCouplingFlow.Stmt : Prop :=
  BlockIntegralIsFinitePositive ∧
  ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → Odd b →
    ∃ C > (0 : ℝ), ∃ g₀ > (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ g₀ →
      CriticalObjectsWellDefined g ∧ ∃ m₀ : ℕ,
        (∀ m : ℕ, m₀ ≤ m →
          0 < renormalizedCoupling g b m ∧
          renormalizedCoupling g b (m + 1) < renormalizedCoupling g b m ∧
          |renormalizedCoupling g b (m + 1) -
              (renormalizedCoupling g b m - 9 * log b / (8 * π ^ 2) * renormalizedCoupling g b m ^ 2)| ≤
            C * renormalizedCoupling g b m ^ 3) ∧
        ∃ Cg : ℝ, ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
          |renormalizedCoupling g b m - 8 * π ^ 2 / (9 * log ((b : ℝ) ^ m))| ≤
            Cg * log (log ((b : ℝ) ^ m)) / log ((b : ℝ) ^ m) ^ 2

end Phi44

module

public import KPZ.Defs.MatrixMeasurements

/-!
# Paper 1: the test function `f = -Δρ_{1/4}` of Theorem B

Paper 1 fixes the test function of its Theorem B: "Let `f = -Δρ_{1/4}`, a smooth radial function
with integral zero supported near the origin" (`paper-weak/sections/03-results.tex:47`), with
`ρ = η * η` and `ρ_ε(x) = ε⁻² ρ(x/ε)` (`paper-weak/sections/01-introduction.tex:15`). Draft 4 and
its Lean let the bump `ψ` vary (`KPZ.MatrixBump`, `f = -Δ(ψ * ψ)`, `KPZ.radialTestNumerator`).
The paper-1 test is the original paper's test for the bump `ψ = η_{1/4}`, `ψ(x) = 16 η(4x)`
(`KPZ.rescale (1/4) η`): this bump is a `KPZ.MatrixBump` (its support lies in the closed disk of
radius `1/32`), and `ψ * ψ = ρ_{1/4}`.

Lean form. `ρ` is `KPZ.Mollifier.autocorr η = η ⋆ η̌`, which is `η * η` of paper 1 since `η` is
radial; `ρ_{1/4}` is `KPZ.rescale (1/4) η.autocorr`. A construction of the bump is
`KPZ.Weak.testBump` (`KPZ/Proofs/Weak/Lemmas/TestBump.lean`).
-/

@[expose] public noncomputable section

open scoped Laplacian

namespace KPZ.Weak

/-- The test function of paper 1 (`paper-weak/sections/03-results.tex:47`), `f = -Δρ_{1/4}`, is
the original paper's test `-Δ(ψ * ψ)` for the bump `ψ = η_{1/4}`: there is a `KPZ.MatrixBump` whose function
is `η_{1/4}`, and for every such bump `KPZ.radialTestNumerator ψ = -Δρ_{1/4}`. -/
def TestBump.Stmt : Prop :=
  ∀ η : Mollifier,
    (∃ ψ : MatrixBump, (ψ.val : Plane → ℝ) = rescale (1 / 4) η) ∧
    ∀ ψ : MatrixBump, (ψ.val : Plane → ℝ) = rescale (1 / 4) η →
      radialTestNumerator ψ = fun x => -Δ (rescale (1 / 4) η.autocorr) x

end KPZ.Weak

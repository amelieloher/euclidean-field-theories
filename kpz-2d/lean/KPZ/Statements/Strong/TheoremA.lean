module

public import KPZ.Defs.Strong.Units

/-!
# Paper 2, Theorem A: growth of the fluctuations, in units of `R_*`

Source: `paper-strong/sections/01-introduction.tex:118–125` (`t.A`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZ.Strong

/-- **Theorem A of paper 2** (Growth of the fluctuations).

`paper-strong/sections/01-introduction.tex:118–125`: "For every `V > 0` there are `δ ∈ (0, 1/4)`
and `C < ∞`, depending only on `V` and `ρ`, such that for all `0 < v ≤ V` and all `T ≥ S ≥ 1`
`C⁻¹ (T/S)^δ ≤ A(T)/A(S) ≤ C (T/S)^{1/2-δ}`."

Lean form: `ρ = η ∗ η` is given by the mollifier `η`; `A` is `size` (Definition 1.1, units of
`R_*`, cutoff `e^{-2π/v}`, on the plane), computed for an arbitrary white noise `ξ` on `ℝ × ℝ²` on
an arbitrary probability space (it does not depend on them). The constants are chosen before the
noise and before `v, S, T`. `C < ∞` is written `1 ≤ C`, which is no restriction. -/
def TheoremA.Stmt : Prop :=
  ∀ η : Mollifier, ∀ V : ℝ, 0 < V →
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 1 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
      ∀ v : ℝ, 0 < v → v ≤ V →
      ∀ S T : ℝ, 1 ≤ S → S ≤ T →
        C⁻¹ * (T / S) ^ δ ≤ size η v P ξ T / size η v P ξ S ∧
        size η v P ξ T / size η v P ξ S ≤ C * (T / S) ^ (1 / 2 - δ)

end KPZ.Strong

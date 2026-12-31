module

public import KPZ.Defs.Sec09a.Level

/-!
# Paper 2, Lemmas 5.13, 5.16 and 5.18 (steps of the lower bound, stated on their own)

Source: `paper-strong/sections/05-lower.tex:518–520` (`l.nolevel`), `:628–630` (`l.tends`),
`:711–716` (`l.double`). In the combined paper these are steps of proofs (Step 1 of the proof of
Proposition 9.17; Steps 1 and 2 of the proof of Lemma 9.13), and the Lean has them as lemmas of
the proof files (`KPZ.SizeGrowsProof.exclude_level`, `KPZ.LongFlat.logarithmBoundOfLocalTests`,
`KPZ.LongFlat.hatGrowthSizeMaxDoubling`).

As for all the statements of Section 5 in the Lean, the strength and the cutoff are any `(d, v)` in
the two-sided window `𝔉_±(Cw)` (`TwoSidedWindow Cw d v`), with constants depending on `η` and `Cw`.
Paper 2 states Section 5 for `0 < v ≤ V` in units of `R_*` (cutoff `e^{-2π/v}`), which lies in
`𝔉_±(max V 1)` (`KPZ.Strong.starWindow`). The noise is a regular white noise on the plane on any
probability space, as in the Section-9 statements of the Lean (`SizeGrows.Stmt`).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Strong

/-- **Lemma 5.13 of paper 2** (No level).

`paper-strong/sections/05-lower.tex:518–520`: "There is `θ₀ > 0` such that there is no `θ`-level
with `θ ≤ θ₀`."

Lean form: a `θ`-level (Definition 5.10, `d.level`, `05-lower.tex:415–429`) is `IsLevel η Cw θ`
(the Lean `ε`-level of Definition 9.12 of the combined paper, which has the same four clauses), for parameters in
`𝔉_±(Cw)` and a regular white noise. `θ₀` depends on `η` and `Cw`. -/
def NoLevel.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ θ : ℝ, θ ≤ θ₀ → ∀ (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ),
        ¬ IsLevel η Cw θ P ξ d v N s a b ℓ

/-- **Lemma 5.16 of paper 2** (The size tends to infinity).

`paper-strong/sections/05-lower.tex:628–630`: "`A(T) ≥ c(log T)^{1/5}` for all integers `T ≥ 4`."

Lean form: `A(T) = twoEndedGrowthSize η d v P ξ T` (Definition 1.1 at the cutoff `d`), for every
`(d, v) ∈ 𝔉_±(Cw)`; `c > 0` depends on `η` and `Cw`. -/
def SizeTendsToInfinity.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ T : ℕ, 4 ≤ T →
        c * Real.log T ^ (1 / 5 : ℝ) ≤ twoEndedGrowthSize η d v P ξ T

/-- **Lemma 5.18 of paper 2** (Doubling).

`paper-strong/sections/05-lower.tex:711–716`: "There are `P` and `s₁` such that, with
`b = Â*(t)`, `Â*(t b^P) > 2b` for all real `t ≥ s₁`."

Lean form: `Â* = hatGrowthSizeMax` (the running maximum of `Â(j)` over integers `4 ≤ j ≤ t`,
`05-lower.tex:16`), for every `(d, v) ∈ 𝔉_±(Cw)`; the exponent is called `p` (the paper's `P`;
the letter `P` is the probability measure here), and `p > 0`, `s₁ ≥ 4` depend on `η` and `Cw`. -/
def Doubling.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∃ p s₁ : ℝ, 0 < p ∧ 4 ≤ s₁ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t : ℝ, s₁ ≤ t →
        2 * hatGrowthSizeMax η d v P ξ t <
          hatGrowthSizeMax η d v P ξ (t * hatGrowthSizeMax η d v P ξ t ^ p)

end KPZ.Strong

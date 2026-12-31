module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window

/-!
# Why the size grows: Lemma 9.16, Proposition 9.17, Corollary 9.18

Conventions as in `Sec09a/Deficit.lean`: parameters `(d, v) ∈ 𝔉_±(Cw)` on the plane, constants
depending on `Cw`, `η` and the named parameters. `A = twoEndedGrowthSize`, `Â = hatGrowthSize`.

The noise is a regular white noise (`IsRegularWhiteNoise`). The proofs evaluate the noise at
random arguments (maximisers chosen from the noise, sampled cuts, trials at end points chosen from
the exterior noise), and only for a regular noise do such evaluations not depend on the version of
the noise. Nothing is lost: every white noise has a regular version with the same
finite-dimensional laws (`Foundations.RegularVersion`), and the laws of the heights are the same
for both (`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.16** (Fluctuations after a new maximum).

"Let `δ ∈ (0, 1/100)`. There are `c > 0` and `s₀`, depending on `δ`, `u⋆` and `η`, such that
`A(t) ≥ cÂ(s)` for every new maximum `s ≥ s₀` of `Â(j)/j^δ` and every real `t ≥ 2s`."

A new maximum is `IsRatioMax … δ s s` (Section 9.1). -/
def AfterNewMax.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
  ∃ c s₀ : ℝ, 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ s : ℕ, s₀ ≤ s → IsRatioMax η d v P ξ δ s s →
  ∀ t : ℝ, 2 * s ≤ t →
    c * hatGrowthSize η d v P ξ s ≤ twoEndedGrowthSize η d v P ξ t

/-- **Proposition 9.17** (Why the size grows), together with the bound (9.19) of its proof
(Step 2).

"There are `δ ∈ (0, 1/100)` and `c > 0`, depending only on `u⋆` and `η`, such that for all
parameters in `𝔖(u⋆)` and all real `T ≥ S ≥ 2`, `A(T)/A(S) ≥ c(T/S)^δ`."
(9.19): "`A(S) ≤ Â(S) ≤ CA(T)(S/T)^δ` `(2 ≤ S ≤ T)`."

Lean form: the conclusion adds (9.19) with its constant `C`. Corollary 9.18 uses it at `S = T`
(with Lemma 9.3), and Section 9.4 uses `Â(s) + log s ≤ CA(s)`; the displayed bound alone does
not give `Â ≤ CA`. -/
def SizeGrows.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ δ c C : ℝ, 0 < δ ∧ δ < 1 / 100 ∧ 0 < c ∧ 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ S T : ℝ, 2 ≤ S → S ≤ T →
    c * (T / S) ^ δ ≤ twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ S ∧
    hatGrowthSize η d v P ξ S ≤ C * twoEndedGrowthSize η d v P ξ T * (S / T) ^ δ

/-- **Corollary 9.18** (The mean and high values).

"There are `C` and `T₀`, depending only on `u⋆` and `η`, such that for all parameters in
`𝔖(u⋆)` and all real `T ≥ 2`, `|𝖣(T)| ≤ CA(T)`, and, if `T ≥ T₀`,
`P[𝔉_T > γ̄T + zA(T)] ≥ e^{-C(1+z)²}` `(z ≥ 0)`." -/
def MeanAndHighValues.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw →
  ∃ C T₀ : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ T : ℝ, 2 ≤ T →
    |deficit η d v P ξ T| ≤ C * twoEndedGrowthSize η d v P ξ T ∧
    (T₀ ≤ T → ∀ z : ℝ, 0 ≤ z →
      Real.exp (-(C * (1 + z) ^ 2)) ≤
        P.real {ω | velocity η d v P ξ * T + z * twoEndedGrowthSize η d v P ξ T <
          twoEndedHeight η d v ξ 0 T 0 0 ω})

end KPZ

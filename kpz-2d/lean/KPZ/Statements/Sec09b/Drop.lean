module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-!
# Lemma 9.24 and Proposition 9.25: grouping lowers the energy; growth slower than `√T`

Setting as in `Sec09b/Partition.lean`: the plane, a regular white noise `ξ`, `(d, v) ∈ 𝔉_±(C₀)`,
`A(s) = twoEndedGrowthSize … s`, `𝔉_t = twoEndedHeight … 0 t 0 0`, and the energy
`ℰ_t(s) = partitionEnergy P ξ 𝔉_t s n` of the partition of `[0, t]`, `t = ns`, into `n` intervals of
length `s`.

The noise is a regular white noise (`IsRegularWhiteNoise`), for all statements of Sections 8 and 9.
The proofs evaluate the noise at random arguments (through
Lemma 9.22, Lemma 9.23 and Lemma 9.20: end points that depend on the noise), and only for a
regular noise do such evaluations not depend on the version of the noise. Nothing is lost: every
white noise has a regular version with the same finite-dimensional laws
(`Foundations.RegularVersion`), and the laws of the heights are the same for both
(`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.24** (Grouping lowers the energy):
"For every `ε > 0` there are `s₀ < ∞` and an integer `J ≥ 2` such that for real `s ≥ s₀` and
integers `n` divisible by `J`, with `t = ns`, `ℰ_t(s) ≤ 8{ℰ_t(s) - ℰ_t(Js)} + ε n A(s)²`."

Differences of form:
* parameters in `𝔉_±(C₀)`, constants depending on `η, C₀, ε` (stronger);
* `ℰ_t(Js)` is the energy of the partition into `n / J` intervals of length `Js`
  (`partitionEnergy … (J s) (n / J)`, exact division since `J ∣ n`);
* `n = 0` is allowed, as in the paper (both sides vanish then). -/
def GroupingLowersEnergy.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ ε : ℝ, 0 < ε →
    ∃ s₀ : ℝ, ∃ J : ℕ, 2 ≤ J ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
      ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, J ∣ n →
        let F : Ω → ℝ := twoEndedHeight η d v ξ 0 (n * s) 0 0
        partitionEnergy P ξ F s n ≤
          8 * (partitionEnergy P ξ F s n - partitionEnergy P ξ F (J * s) (n / J)) +
            ε * n * twoEndedGrowthSize η d v P ξ s ^ 2

/-- **Proposition 9.25** (Why it grows more slowly than `√T`):
"There are `c_* < 1/2` and `C`, depending only on `u_⋆` and `η`, such that for all parameters in
`𝔖(u_⋆)` and all real `T ≥ S ≥ 2`, `A(T)/A(S) ≤ C (T/S)^{c_*}`."

Differences of form:
* parameters in `𝔉_±(C₀)` (all `d, v` with `TwoSidedWindow C₀ d v`), constants depending on `η` and
  `C₀`. Every parameter in `𝔖(u_⋆)` lies in `𝔉_±(C₀)` for a `C₀` depending
  on `u_⋆, η` only (by Proposition 5.4), so this is the paper's
  statement and more;
* `A` is `twoEndedGrowthSize`, the paper's `A(T) = 1 + sd[𝔉_T]` (Section 9.1) in units of
  `R_e` with cutoff `d`; it equals `growthSize` of Theorem A at `d = exitCutoff`
  (`Foundations.GrowthSizeWellDefined`). -/
def GrowthUpperBound.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ cStar C : ℝ, cStar < 1 / 2 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
      ∀ S T : ℝ, 2 ≤ S → S ≤ T →
        twoEndedGrowthSize η d v P ξ T / twoEndedGrowthSize η d v P ξ S ≤ C * (T / S) ^ cStar

end KPZ

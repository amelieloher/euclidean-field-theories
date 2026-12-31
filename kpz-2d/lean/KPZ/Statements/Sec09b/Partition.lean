module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-!
# Lemma 9.19: displacement on a partition

Setting of Section 9 (Section 9.1): the plane (`l = ∞`), a white
noise `ξ` on `ℝ × ℝ²`, and parameters `(d, v)` in the two-sided window `𝔉_±(C₀)`
(`TwoSidedWindow`), with constants depending only on `η` and `C₀`. In the paper the parameters
lie in `𝔖(u⋆)` and the constants depend on `u⋆, η`; `𝔖(u⋆) ⊆ 𝔉_±(C₀)` for `C₀` large depending
on `u⋆, η` (Proposition 5.4), so the statement here is stronger. The proof uses the
parameters only through Lemma 9.4, Lemma 9.3, Lemma 8.3, Lemma 8.6, Lemma 8.7,
Corollary 9.18 and Proposition 9.17, all stated on `𝔉_±(C₀)` or on `𝔉(C₀) ⊇ 𝔉_±(C₀)`.

Notation: `A(r) = twoEndedGrowthSize η d v P ξ r = 1 + sd[𝔉_r]`, `γ̄ = velocity η d v P ξ`,
`P_* = heightSampledLaw η d v P ξ t` the joint law of the noise and the sampled path `Y` of
`𝔉_t = 𝔉_{0,t}(0,0)`, `t = ns`.

The noise is a regular white noise (`IsRegularWhiteNoise`), for all statements of Sections 8 and 9.
The proofs evaluate the noise at random arguments (the
sampled path, positions at the ends of the intervals of the partition), and only for a regular noise
do such evaluations not depend on the version of the noise. Nothing is lost: every white noise has
a regular version with the same finite-dimensional laws (`Foundations.RegularVersion`), and the
laws of the heights are the same for both (`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.19** (Displacement on a partition):
"For real `s ≥ 4` and `z ≥ 0` and integers `n ≥ 1`, with `t = ns` and `Y` the sampled path of `𝔉_t`,
`(1/n) ∑_{j<n} E_*[sup_{js ≤ r ≤ (j+1)s} |Y_r - Y_{js}|²] ≤ C s A(s)`,
`(1/n) ∑_{j<n} P_*[𝔉_{js,(j+1)s}(Y_{js}, Y_{(j+1)s}) > γ̄ s + z A(s)] ≤ C e^{-cz}`."

Differences of form:
* parameters in `𝔉_±(C₀)` with constants depending on `η, C₀` (stronger, see the module doc);
* the averages `(1/n) ∑` are written as `∑ ≤ n · (bound)`;
* the expectation of the supremum is a lower Lebesgue integral of an `ℝ≥0∞`-valued supremum,
  and the probabilities are measures of sets in `ℝ≥0∞`, so no integrability is presupposed;
* `C, c` are chosen before `z` (the paper's `C, c` do not depend on `z`), with `c > 0`. -/
def PartitionDisplacement.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ C c : ℝ, 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
      ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n →
        ((∑ j ∈ Finset.range n,
            ∫⁻ p, (⨆ r ∈ Set.Icc ((j : ℝ) * s) ((j + 1) * s),
              ENNReal.ofReal (‖p.2 r - p.2 ((j : ℝ) * s)‖ ^ 2))
              ∂heightSampledLaw η d v P ξ (n * s)) ≤
          ENNReal.ofReal (n * (C * s * twoEndedGrowthSize η d v P ξ s))) ∧
        ∀ z : ℝ, 0 ≤ z →
          (∑ j ∈ Finset.range n,
              heightSampledLaw η d v P ξ (n * s)
                {p | velocity η d v P ξ * s + z * twoEndedGrowthSize η d v P ξ s <
                  twoEndedHeight η d v ξ ((j : ℝ) * s) ((j + 1) * s) (p.2 ((j : ℝ) * s))
                    (p.2 ((j + 1) * s)) p.1}) ≤
            ENNReal.ofReal (n * (C * Real.exp (-(c * z))))

end KPZ

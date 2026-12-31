module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-!
# Lemma 9.20 and Lemma 9.21: one interval seen from the others, and its effect

Setting as in `Sec09b/Partition.lean`: the plane, a regular white noise `ξ`, `(d, v) ∈ 𝔉_±(C₀)`,
constants depending on `η, C₀` (and `p`); `t = ns`, `I_j = [js, (j+1)s]`,
`∂_j = slabEffect P ξ (js) ((j+1)s)` (conditional expectation given the noise off `I_j`),
`V_j = intervalTilt … γ̄ t (js) ((j+1)s)`, and
`Ȳ^j` the sampled path of the mass with the noise removed at the ends of `I_j`
(`endsRemovedSet`), looked at on `I_j`.

The noise is a regular white noise (`IsRegularWhiteNoise`), for all statements of Sections 8 and 9.
The proofs evaluate the noise at random arguments (the
prior and posterior laws of the end points of `I_j`, which depend on the noise), and only for a
regular noise do such evaluations not depend on the version of the noise. Nothing is lost: every
white noise has a regular version with the same finite-dimensional laws
(`Foundations.RegularVersion`), and the laws of the heights are the same for both
(`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.20** (One interval seen from the others):
"For real `s ≥ 4`, `z ≥ 0` and `p ∈ [1,∞)` and integers `n ≥ 1`, with `t = ns`, every `j < n`
satisfies `‖∂_j𝔉_t - ∂_jV_j‖_p ≤ C(p)`, and
`(1/n) ∑_{j<n} E[|V_j|^p] ≤ C(p) A(s)^p`,
`(1/n) ∑_{j<n} P_*[𝔉_{I_j}(Ȳ^j_{js}, Ȳ^j_{(j+1)s}) > γ̄s + zA(s)] ≤ Ce^{-cz}`,
`(1/n) ∑_{j<n} P_*[sup_{r ∈ I_j} |Ȳ^j_r - Ȳ^j_{js}| > z𝔯(s)] ≤ C(1+z)^{-1/2}`."

Differences of form:
* parameters in `𝔉_±(C₀)`, constants depending on `η, C₀` (stronger; module doc of
  `Partition.lean`);
* `C(p)` is a function `Cp` chosen before the probability space, and `C, c` (the tail constants,
  independent of `p` and `z` in the paper) are chosen before `p` and `z`;
* `V_j ∈ L^p` is stated (the paper uses it when it applies `∂_j` and Minkowski to `V_j`);
* the norm is `eLpNorm` (in `ℝ≥0∞`), the probabilities are measures in `ℝ≥0∞`, and the event
  `sup_{r ∈ I_j} |…| > z𝔯` is `∃ r ∈ I_j, |…| > z𝔯`;
* `P_*` in the last two displays is the sampled law after the removal (`sampledLaw` with active
  set `endsRemovedSet t (js) ((j+1)s)`), as in the paper's `Ȳ^j`. -/
def IntervalTilt.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ C c : ℝ, 0 < c ∧ ∃ Cp : ℝ → ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
      ∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n →
        let t : ℝ := n * s
        let A : ℝ := twoEndedGrowthSize η d v P ξ s
        let γ : ℝ := velocity η d v P ξ
        let F : Ω → ℝ := twoEndedHeight η d v ξ 0 t 0 0
        let V : ℕ → Ω → ℝ := fun j => intervalTilt η d v ξ γ t (j * s) ((j + 1) * s)
        let Pbar : ℕ → Measure (Ω × Path) := fun j =>
          sampledLaw η d v P ξ (endsRemovedSet t (j * s) ((j + 1) * s)) 0 t
            (Kernel.const Ω (Measure.dirac (0, 0)))
        (∀ p : ℝ, 1 ≤ p →
          (∀ j < n, eLpNorm (slabEffect P ξ (j * s) ((j + 1) * s) F -
              slabEffect P ξ (j * s) ((j + 1) * s) (V j)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Cp p)) ∧
          (∀ j < n, MemLp (V j) (ENNReal.ofReal p) P) ∧
          (∑ j ∈ Finset.range n, ∫ ω, |V j ω| ^ p ∂P) ≤ n * (Cp p * A ^ p)) ∧
        ∀ z : ℝ, 0 ≤ z →
          ((∑ j ∈ Finset.range n,
              Pbar j {q | γ * s + z * A <
                twoEndedHeight η d v ξ ((j : ℝ) * s) ((j + 1) * s) (q.2 ((j : ℝ) * s))
                  (q.2 ((j + 1) * s)) q.1}) ≤
            ENNReal.ofReal (n * (C * Real.exp (-(c * z))))) ∧
          (∑ j ∈ Finset.range n,
              Pbar j {q | ∃ r ∈ Set.Icc ((j : ℝ) * s) ((j + 1) * s),
                z * growthRadius η d v P ξ s < ‖q.2 r - q.2 ((j : ℝ) * s)‖}) ≤
            ENNReal.ofReal (n * (C * (1 + z) ^ (-(1 / 2 : ℝ))))

/-- **Lemma 9.21** (The effect of one interval):
"For real `s ≥ 4`, integers `n ≥ 1` and `p ∈ [1,∞)`, with `t = ns`,
`(1/n) ∑_{j<n} E[|∂_j𝔉_t|^p] ≤ C(p) A(s)^p`, `sd[𝔉_t]² ≤ ℰ_t(s) ≤ C n A(s)²`.
Consequently `A(T) ≤ C (T/S)^{1/2} A(S)` for real `T ≥ S ≥ 2`."

Differences of form:
* parameters in `𝔉_±(C₀)`, constants depending on `η, C₀` (stronger);
* one constant `C` serves the energy bound and the square-root bound (the paper names both `C`;
  the proof of Proposition 9.25 takes a common one), and `C(p)` is a function `Cp` chosen before
  the probability space;
* `∂_j𝔉_t ∈ L^p` is stated with the moment bound; `sd[𝔉_t]² = variance` (Mathlib's, a true
  variance since `𝔉_t ∈ L²` by `Foundations.TwoEndedIntegrable`);
* `ℰ_t(s) = partitionEnergy P ξ 𝔉_t s n`. -/
def IntervalEffectBound.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ →
    ∃ C : ℝ, ∃ Cp : ℝ → ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
        (∀ s : ℝ, 4 ≤ s → ∀ n : ℕ, 1 ≤ n →
          let F : Ω → ℝ := twoEndedHeight η d v ξ 0 (n * s) 0 0
          let A : ℝ := twoEndedGrowthSize η d v P ξ s
          (∀ p : ℝ, 1 ≤ p →
            (∀ j < n, MemLp (slabEffect P ξ (j * s) ((j + 1) * s) F) (ENNReal.ofReal p) P) ∧
            (∑ j ∈ Finset.range n, ∫ ω, |slabEffect P ξ (j * s) ((j + 1) * s) F ω| ^ p ∂P) ≤
              n * (Cp p * A ^ p)) ∧
          variance F P ≤ partitionEnergy P ξ F s n ∧
          partitionEnergy P ξ F s n ≤ C * n * A ^ 2) ∧
        ∀ S T : ℝ, 2 ≤ S → S ≤ T →
          twoEndedGrowthSize η d v P ξ T ≤
            C * (T / S) ^ (1 / 2 : ℝ) * twoEndedGrowthSize η d v P ξ S

end KPZ

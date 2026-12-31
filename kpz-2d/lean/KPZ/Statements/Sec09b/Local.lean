module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Window

/-!
# Lemma 9.22 and Lemma 9.23: the effect of one interval is local and decorrelates

Setting as in `Sec09b/Partition.lean`: the plane, a regular white noise `ξ`, `(d, v) ∈ 𝔉_±(C₀)`,
constants depending on `η, C₀, ε`; `t = ns`, `I_j = [js, (j+1)s]`,
`∂_j = slabEffect P ξ (js) ((j+1)s)`, `𝔯(s) = growthRadius … s = (s A(s))^{1/2}`.

Random variables "given the noise off `I_j`, depending only on the noise of `I_j` near given points"
are written as functions on the configuration space `NoiseSpace ⊤ → ℝ` (product σ-algebra) composed
with `noiseConfig ξ`; the locality is exact and pointwise (`DependsOnlyOffSlab`,
`DependsLocallyOnSlab`, module doc of `Sec09b/Defs/OneInterval.lean`). The abrupt translation
`𝒯_{j,x}` acts on such variables by replacing `ξ` with `abruptShift ξ (js) ((j+1)s) x`; on `∂_j𝔉_t`
it acts as `∂_j` of the height computed with the shifted noise (the noise off `I_j` is unchanged,
so `𝒯_{j,x}∂_j = ∂_j𝒯_{j,x}`).

The noise is a regular white noise (`IsRegularWhiteNoise`), for all statements of Sections 8 and 9.
The proofs evaluate the noise at random arguments (points
chosen from the noise off `I_j`, and the abrupt translation of the noise), and only for a regular
noise do such evaluations not depend on the version of the noise. Nothing is lost: every white noise
has a regular version with the same finite-dimensional laws (`Foundations.RegularVersion`), and the
laws of the heights are the same for both (`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.22** (The effect of one interval is local):
"For every `ε > 0` there are `C(ε)` and `s₀(ε)` with the following property. Let `s ≥ s₀(ε)` be
real, `n ≥ 1` an integer and `t = ns`. For every `j < n` there are at most `C(ε)` points of `ℝ²`,
functions of the noise off `I_j`, and a random variable `G_j` that, given this noise, depends only
on `ξ_{I_j}` within distance `C(ε)𝔯(s)` of these points, such that
`(1/n) ∑_{j<n} E[(∂_j𝔉_t - ∂_jG_j)²] ≤ ε A(s)²`."

Differences of form:
* parameters in `𝔉_±(C₀)`, constants depending on `η, C₀, ε` (stronger; the proof uses `d ≤ 1`
  (Step 1 of the proof of Lemma 9.22), Lemma 9.20, Corollary 9.18, Lemma 8.3 and Proposition 9.17,
  all on this window);
* `C(ε)` is a natural number `K`: "at most `K` points" is `K` points `c j ζ k`, `k : Fin K`, with
  repetitions allowed (repeating a point changes nothing);
* "functions of the noise off `I_j`" is `c j ∘ noiseConfig ξ` with `c j` measurable on the
  configuration space and `DependsOnlyOffSlab`; "`G_j` … depends only on `ξ_{I_j}` within distance
  `K𝔯(s)` of these points" is `G_j = g j ∘ noiseConfig ξ` with `g j` measurable and
  `DependsLocallyOnSlab (js) ((j+1)s) (K𝔯(s)) (c j) (g j)` (closed disks);
* `G_j ∈ L²` is stated. The clipped log mass satisfies
  `|G_j| ≤ |V_j| + M^(1/4) A(s)`, which gives this membership from Lemma 9.20. It is used in the
  proof of Lemma 9.23 and keeps `∂_jG_j` and the integral free of junk values. -/
def IntervalEffectLocal.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℕ, ∃ s₀ : ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
      ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, 1 ≤ n →
        let F : Ω → ℝ := twoEndedHeight η d v ξ 0 (n * s) 0 0
        let A : ℝ := twoEndedGrowthSize η d v P ξ s
        ∃ c : ℕ → (NoiseSpace ⊤ → ℝ) → Fin K → Plane,
        ∃ g : ℕ → (NoiseSpace ⊤ → ℝ) → ℝ,
          (∀ j < n, Measurable (c j) ∧ Measurable (g j) ∧
            DependsOnlyOffSlab (j * s) ((j + 1) * s) (c j) ∧
            DependsLocallyOnSlab (j * s) ((j + 1) * s) (K * growthRadius η d v P ξ s)
              (c j) (g j) ∧
            MemLp (g j ∘ noiseConfig ξ) 2 P) ∧
          (∑ j ∈ Finset.range n,
              ∫ ω, (slabEffect P ξ (j * s) ((j + 1) * s) F ω -
                slabEffect P ξ (j * s) ((j + 1) * s) (g j ∘ noiseConfig ξ) ω) ^ 2 ∂P) ≤
            n * (ε * A ^ 2)

/-- **Lemma 9.23** (An abrupt translation decorrelates on average),
with `𝒯_{j,x}` from Step 4 of the proof of Lemma 9.22: "For `x ∈ ℝ²`, let `𝒯_{j,x}` replace
`ξ(r,y)` by `ξ(r,y-x)` on `I_j` alone." Statement: "For every `ε > 0` there are `M, s₀ < ∞` such
that for real `s ≥ s₀` and integers `n ≥ 1`, with `t = ns`,
`|∑_{j<n} (πM²𝔯(s)²)⁻¹ ∫_{|x| ≤ M𝔯(s)} E[∂_j𝔉_t · 𝒯_{j,x}∂_j𝔉_t] dx| ≤ ε n A(s)²`."

Differences of form:
* parameters in `𝔉_±(C₀)`, constants depending on `η, C₀, ε` (stronger);
* `𝒯_{j,x}∂_j𝔉_t` is `∂_j` of the height for the noise `abruptShift ξ (js) ((j+1)s) x`
  (module doc);
* the disk is `Metric.closedBall 0 (M𝔯(s))` in `Plane` with Lebesgue measure, `πM²𝔯(s)²` is
  written `π (M𝔯(s))²`; `M > 0` is stated (the paper's `M` is a radius factor);
* integrability of the correlation in `x` over the disk is stated (the paper integrates it, and
  Lemma 9.24 uses the average; the Bochner integral of a non-integrable function would be `0`). -/
def AbruptTranslationDecorrelates.Stmt : Prop :=
  ∀ η : Mollifier, ∀ C₀ : ℝ, 1 ≤ C₀ → ∀ ε : ℝ, 0 < ε →
    ∃ M s₀ : ℝ, 0 < M ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v : ℝ, TwoSidedWindow C₀ d v →
      ∀ s : ℝ, s₀ ≤ s → ∀ n : ℕ, 1 ≤ n →
        let t : ℝ := n * s
        let A : ℝ := twoEndedGrowthSize η d v P ξ s
        let ρ : ℝ := M * growthRadius η d v P ξ s
        let f : ℕ → Ω → ℝ := fun j =>
          slabEffect P ξ (j * s) ((j + 1) * s) (twoEndedHeight η d v ξ 0 t 0 0)
        let Tf : ℕ → Plane → Ω → ℝ := fun j x =>
          slabEffect P ξ (j * s) ((j + 1) * s)
            (twoEndedHeight η d v (abruptShift ξ (j * s) ((j + 1) * s) x) 0 t 0 0)
        let corr : ℕ → Plane → ℝ := fun j x => ∫ ω, f j ω * Tf j x ω ∂P
        (∀ j < n, IntegrableOn (corr j) (Metric.closedBall 0 ρ)) ∧
        |∑ j ∈ Finset.range n,
            (Real.pi * ρ ^ 2)⁻¹ * (∫ x in Metric.closedBall (0 : Plane) ρ, corr j x)| ≤
          ε * n * A ^ 2

end KPZ

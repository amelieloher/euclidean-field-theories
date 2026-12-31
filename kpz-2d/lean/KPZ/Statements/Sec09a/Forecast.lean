module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Window
public import Mathlib.Probability.Moments.Variance

/-!
# Forecasts: Lemma 9.11

The setting is that of Section 9.2 ("A sampled cut").

`Y` is the sampled path of `𝔉_N` for an integer `N ≥ 64` (`P_* = heightSampledLaw … N`), and `k`
is uniform on a run of `n ≥ N/8` consecutive integers in `[N/4, 3N/4]` (`IsForecastRun N a n`,
run `a, …, a+n-1`), independent of the noise and of `Y`. A probability under `P_*` with this `k`
is the average over the run of the probabilities at fixed `k` (`runAverage`).

`[Y_k]_i = squareIndex i (Y k)` is the index of the dyadic square of side `2^i` containing `Y_k`.
"A set `𝒦_k ⊂ ℤ²` of at most `n'` elements determined by `ξ_{[0,k]}` and `k`" is a family
`𝒦 : ℕ → Ω → Finset ℤ²` with `card ≤ n'` and `𝒦 k` measurable up to null sets with respect to
the noise on the time slab `[0, k]` (`IsRandomFinsetIn`), for each `k` in the run; the reversed
version uses `[k, N]`. The forward and reversed versions are one statement with a disjunctive
hypothesis.

The lemma is split: part (i) has constants depending on `ε` only (`δ` does not occur in it), part
(ii) on `ε` and `δ`.

The noise is a regular white noise (`IsRegularWhiteNoise`). The proofs evaluate the noise at
random arguments (the sampled path, lists chosen from the noise, tests at random positions), and
only for a regular noise do such evaluations not depend on the version of the noise. Nothing is
lost: every white noise has a regular version with the same finite-dimensional laws
(`Foundations.RegularVersion`), and the laws of the heights are the same for both
(`Foundations.TwoEndedLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 9.11 (i)** (Forecasts).

"Let `ε > 0` … There are `C, T₀`, depending on `ε`, `δ`, `u⋆` and `η`, with the following
property. Let `n` be the length of the run of `k`, and let `𝒦_k ⊂ ℤ²` be a set of at most `n'`
elements determined by `ξ_{[0,k]}` and `k`. (i) `P_*[[Y_k]_0 ∈ 𝒦_k] ≤ ε + C sd[𝔉_N] √(n'/n)`.
… The same bounds hold with time reversed, that is, for `𝒦_k` determined by `ξ_{[k,N]}` and `k`."

Lean form: `C` depends on `ε` (and `Cw`, `η`) only; `T₀` does not occur in (i). `n'` is real
(in the paper: "If `n' < 1` there is nothing to prove"). -/
def Forecast.partI.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N a n : ℕ, IsForecastRun N a n →
  ∀ (n' : ℝ) (K : ℕ → Ω → Finset (Fin 2 → ℤ)),
    (∀ k ω, ((K k ω).card : ℝ) ≤ n') →
    ((∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab 0 k)) (K k)) ∨
      (∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab k N)) (K k))) →
    runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real
        {p | squareIndex 0 (p.2 k) ∈ K k p.1}) ≤
      ε + C * Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) * Real.sqrt (n' / n)

/-- **Lemma 9.11 (ii)** (Forecasts).

"Let `ε > 0` and `δ ∈ (0, 1/100)`. There are `C, T₀`, depending on `ε`, `δ`, `u⋆` and `η` … (ii)
Suppose that `N = sT` with integers `s ≥ 4`, `i ≥ 0` and `T₀ ≤ T ≤ s`, that `s` maximises
`Â(j)/j^δ` over the integers `4 ≤ j ≤ N`, and that `4^i ≤ sÂ(s) < 4^{i+1}` and `n' ≤ T`. Then
`P_*[[Y_k]_i ∈ 𝒦_k] ≤ ε + (C sd[𝔉_N]/Â(s)) √(n'/T)`. The same bounds hold with time reversed."

Lean form: "`s` maximises `Â(j)/j^δ` over `4 ≤ j ≤ N`" is `IsRatioMax … δ s N`. -/
def Forecast.partII.Stmt : Prop :=
  ∀ η : Mollifier, ∀ Cw : ℝ, 1 ≤ Cw → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → δ < 1 / 100 →
  ∃ C T₀ : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ d v : ℝ, TwoSidedWindow Cw d v →
  ∀ N a n : ℕ, IsForecastRun N a n →
  ∀ s T i : ℕ, N = s * T → 4 ≤ s → T₀ ≤ T → T ≤ s → IsRatioMax η d v P ξ δ s N →
    (4 : ℝ) ^ i ≤ s * hatGrowthSize η d v P ξ s → s * hatGrowthSize η d v P ξ s < 4 ^ (i + 1) →
  ∀ (n' : ℝ) (K : ℕ → Ω → Finset (Fin 2 → ℤ)), n' ≤ T →
    (∀ k ω, ((K k ω).card : ℝ) ≤ n') →
    ((∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab 0 k)) (K k)) ∨
      (∀ k ∈ Finset.Ico a (a + n), IsRandomFinsetIn P (noiseSigma ξ (timeSlab k N)) (K k))) →
    runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real
        {p | squareIndex i (p.2 k) ∈ K k p.1}) ≤
      ε + C * Real.sqrt (variance (twoEndedHeight η d v ξ 0 N 0 0) P) /
        hatGrowthSize η d v P ξ s * Real.sqrt (n' / T)

end KPZ

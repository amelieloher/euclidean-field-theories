module

public import KPZ.Statements.Strong.TheoremC
public import KPZ.Statements.Sec11.Attraction

/-!
# Paper 2, Lemma 10.3: attraction on a large event, in the one-case form of paper 2

Source: `paper-strong/sections/10-uniqueness.tex:189–206` (`l.families`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

/-- **Lemma 10.3 of paper 2** (Attraction on a large event), for strong limits in a window.

`paper-strong/sections/10-uniqueness.tex:189–206`: "Let `k ≥ 1`. There are `C, c > 0`, depending
only on `k`, and events `(Ω_S)_{S>0}`, increasing in `S`, with `P[Ω_S^c] ≤ CS^{-c}`, such that the
following holds on `Ω_S`. For every `T ≥ S` and every continuous `f` with
`|f(y) - f(0)| ≤ S^{-2/25}(T + |y|)` for all `y ∈ ℝ²` (e.uniqueness.slow), we have
`h^{f,T}_t(x) - h^{f,T}_0(0) = h_t(x)` for all `(t,x) ∈ E_k`."

Lean form. `(𝓛, h)` is a strong limit in the two-sided window `𝔉_±(Cw)` (`IsStrongLimit η Cw`),
which contains the strong limits of paper 2 in units of `R_*` with `v ≤ V` for `Cw = max V 1`
(`AttractionOnLargeEvent.Stmt` below). The constants depend on `η`, `Cw` and `k`
(paper: "on `k`", the standing parameters `V, ρ` being fixed). The events are indexed by `S > 0`
(`Set.Ioi 0`), monotone, measurable in the completion (`NullMeasurableSet`), as in the combined paper's
Lean Lemma 11.15 (`strong_limit_attracts_moving_heights.Stmt`). The identity
`h^{f,T}_t(x) - h^{f,T}_0(0) = h_t(x)` on `E_k = [-k,k] × B̄_k` is `AttractsOn … (observationBox k) T f`,
which also asserts that both maxima are attained.

Difference from the combined paper (Lemma 11.15): it has two cases (the growth envelope
`T^{1/50}(1+|y|)^{9/10}`, and families `f_T` with `[f_T]_T → 0`, for large `T`). Paper 2 has the one
case above, which contains both. -/
def AttractionOnLargeEventWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ k : ℕ, 1 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∃ good : Set.Ioi (0 : ℝ) → Set Ω, Monotone good ∧
      ∀ S, NullMeasurableSet (good S) P ∧
        P (good S)ᶜ ≤ ENNReal.ofReal (C * (S : ℝ) ^ (-c)) ∧
        ∀ ω ∈ good S, ∀ T : ℝ, (S : ℝ) ≤ T → ∀ f : Height,
          (∀ y : Plane, |f y - f 0| ≤ (S : ℝ) ^ (-2 / 25 : ℝ) * (T + ‖y‖)) →
          AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f

/-- **Lemma 10.3 of paper 2** (Attraction on a large event), as printed: for the strong limits of
paper 2 (units of `R_*`, strengths `v ≤ V`, `IsStarStrongLimit`).

`paper-strong/sections/10-uniqueness.tex:189–206`; see `AttractionOnLargeEventWindow.Stmt` for the
quotation and the encoding. The constants depend on `η` (`ρ = η ∗ η`), `V` and `k`. -/
def AttractionOnLargeEvent.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V →
  ∀ k : ℕ, 1 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
    ∃ good : Set.Ioi (0 : ℝ) → Set Ω, Monotone good ∧
      ∀ S, NullMeasurableSet (good S) P ∧
        P (good S)ᶜ ≤ ENNReal.ofReal (C * (S : ℝ) ^ (-c)) ∧
        ∀ ω ∈ good S, ∀ T : ℝ, (S : ℝ) ≤ T → ∀ f : Height,
          (∀ y : Plane, |f y - f 0| ≤ (S : ℝ) ^ (-2 / 25 : ℝ) * (T + ‖y‖)) →
          AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f

end KPZ.Strong

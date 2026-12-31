module

public import KPZ.Statements.Strong.TheoremC
public import KPZ.Statements.Sec11.Meetings

/-!
# Paper 2, Lemma 9.4: a meeting interval, at a level in `[z₀, z₀⁸]`

Source: `paper-strong/sections/09-meetings.tex:260–262` (`l.meeting`); the meeting interval is
defined at `:250–256`, and the proof ends at `:320` with `c₀ = exp(−C₀z₀^{16})/2`.

Draft-4 Lemma 11.10 (`strong_limit_meeting_interval_positive_probability`) has the level in
`[z₀, z₀^C]`. Paper 2 has `[z₀, z₀⁸]`, the range of the level of Lemma 9.3 (`l.level`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Strong

/-- **Lemma 9.4 of paper 2**, in the form of Lemma 11.10 of the combined paper (with the uniform growth bounds
`HasUniformGrowthBounds η Cw δ cStar G` as a hypothesis) and the range `[z₀, z₀⁸]` of paper 2. This
is `strong_limit_meeting_interval_positive_probability.Stmt` with `z₀ ^ C` replaced by `z₀ ^ 8`. -/
def MeetingIntervalGrowth.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G α ζ : ℝ), 1 ≤ Cw →
    HasUniformGrowthBounds η Cw δ cStar G → 0 < α → 0 < ζ → ζ ≤ 1 / 100 →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ z₀ ≥ C, ∃ c : ℝ, 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∃ z ∈ Icc z₀ (z₀ ^ (8 : ℕ)),
      NullMeasurableSet {ω | IsMeetingInterval (Z ω).1 0 α ζ z} P ∧
      ENNReal.ofReal c ≤ P {ω | IsMeetingInterval (Z ω).1 0 α ζ z}

/-- **Lemma 9.4 of paper 2** (A meeting interval), for strong limits in a window `𝔉_±(Cw)`.

`paper-strong/sections/09-meetings.tex:260–262`: "Let `0 < ζ ≤ 1/100`. There is `C`, depending
only on `ζ`, and for each `z₀ ≥ C` a number `c₀ > 0`, depending only on `ζ` and `z₀`, such that
every strong limit has a level `z ∈ [z₀, z₀⁸]` at which clauses (1), (2) and (3) hold together
with probability at least `c₀`."

Lean form. The clauses (1)–(3) of `:250–256` on `[0,1]` are `IsMeetingInterval 𝓛 0 α ζ z`. The
exponent of the weight in clause (2) is any `α > 0` (the paper has `α = δ/6`); the constants
depend also on `α`, `η` and `Cw`. The event is measurable in the completion. -/
def MeetingIntervalWindow.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw → ∀ α ζ : ℝ, 0 < α → 0 < ζ → ζ ≤ 1 / 100 →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ z₀ ≥ C, ∃ c : ℝ, 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∃ z ∈ Icc z₀ (z₀ ^ (8 : ℕ)),
      NullMeasurableSet {ω | IsMeetingInterval (Z ω).1 0 α ζ z} P ∧
      ENNReal.ofReal c ≤ P {ω | IsMeetingInterval (Z ω).1 0 α ζ z}

/-- **Lemma 9.4 of paper 2**, as printed: for the strong limits of paper 2 (units of `R_*`,
strengths `v ≤ V`, `IsStarStrongLimit`). Same encoding as `MeetingIntervalWindow.Stmt`; the
constants depend on `η`, `V`, `α` and `ζ`. -/
def MeetingInterval.Stmt : Prop :=
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∀ α ζ : ℝ, 0 < α → 0 < ζ → ζ ≤ 1 / 100 →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ z₀ ≥ C, ∃ c : ℝ, 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
    ∃ z ∈ Icc z₀ (z₀ ^ (8 : ℕ)),
      NullMeasurableSet {ω | IsMeetingInterval (Z ω).1 0 α ζ z} P ∧
      ENNReal.ofReal c ≤ P {ω | IsMeetingInterval (Z ω).1 0 α ζ z}

end KPZ.Strong

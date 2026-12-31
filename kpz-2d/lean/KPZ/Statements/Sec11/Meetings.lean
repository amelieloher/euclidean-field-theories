module

public import KPZ.Statements.Sec11.Limit

/-! # Disjoint crossings, meeting intervals and good scales -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ

/-- **Lemma 11.8.** For `M ≥ 1` and `z > z'` the
probability of two disjoint optimal paths on `[0,1]`, with endpoints in `B̄_M` and both gains at
least `z`, is bounded by the square of the probability of a gain supremum over
`B_(M+1) × B_(M+1)` at least `z'`.

The event is measurable in the completion as in Section 11.4. The open-disk supremum is
in `EReal`; on this bounded region continuity bounds it on the compact closure. The paths
are tested only on their indicated interval. -/
def strong_limit_disjoint_path_probability_le_sq.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∀ M z z' : ℝ, 1 ≤ M → z' < z →
      let event := {ω | ∃ X Y : Path,
        IsOptimalPath (Z ω).1 0 1 zero_lt_one X ∧
        IsOptimalPath (Z ω).1 0 1 zero_lt_one Y ∧
        (∀ u ∈ ({0, 1} : Set ℝ), ‖X u‖ ≤ M ∧ ‖Y u‖ ≤ M) ∧
        ¬ PathsMeetIn (Icc 0 1) X Y ∧
        z ≤ landscapeGain (Z ω).1 0 1 zero_lt_one (X 0) (X 1) ∧
        z ≤ landscapeGain (Z ω).1 0 1 zero_lt_one (Y 0) (Y 1)}
      NullMeasurableSet event P ∧
      P event ≤ (P {ω | (z' : EReal) ≤
        ⨆ (x : Plane) (y : Plane) (_ : ‖x‖ < M + 1 ∧ ‖y‖ < M + 1),
          (landscapeGain (Z ω).1 0 1 zero_lt_one x y : EReal)}) ^ (2 : ℕ)

/-- **Lemma 11.10.** Given `α > 0` and `0 < ζ ≤ 1/100`,
for every `z₀ ≥ C` there is `c(z₀) > 0` such that every strong limit has a level
`z ∈ [z₀,z₀^C]` where the three meeting conditions hold together with probability at least `c`.

The event uses `IsMeetingInterval` with left endpoint zero and is measurable in the completion.
Its three clauses use the gain at the origin, the global upper envelope, and meeting of both
paths with endpoints in the closed disk and gains at least `99z/100`. -/
def strong_limit_meeting_interval_positive_probability.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G α ζ : ℝ), 1 ≤ Cw →
    HasUniformGrowthBounds η Cw δ cStar G → 0 < α → 0 < ζ → ζ ≤ 1 / 100 →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ z₀ ≥ C, ∃ c : ℝ, 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∃ z ∈ Icc z₀ (z₀ ^ C),
      NullMeasurableSet {ω | IsMeetingInterval (Z ω).1 0 α ζ z} P ∧
      ENNReal.ofReal c ≤ P {ω | IsMeetingInterval (Z ω).1 0 α ζ z}

/-- **Lemma 11.12.** At scales `r_i = 8^i r₀`,
the event that no index in `[i₀,i₀+m)` is good has probability at most `C exp(-cm)`.
Allowed starts, ends and meeting times are those of Lemma 11.12.
The conclusion also quantifies over the observation time by translation,
and the event is measurable in the completion. -/
def strong_limit_no_good_scale_tail.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∀ (τ r₀ : ℝ) (hr₀ : 0 < r₀) (i₀ m : ℕ), 1 ≤ m →
      let r := fun i : ℕ => (8 : ℝ) ^ i * r₀
      let hr := fun i => mul_pos (pow_pos (by norm_num : (0 : ℝ) < 8) i) hr₀
      let bad := {ω | ∀ i ∈ Ico i₀ (i₀ + m),
        ¬ IsGoodScaleAt (Z ω).1 τ (r i) (limitSize P (fun ω' => (Z ω').1) (r i) (hr i))}
      NullMeasurableSet bad P ∧ P bad ≤ ENNReal.ofReal (C * Real.exp (-c * m))

end KPZ

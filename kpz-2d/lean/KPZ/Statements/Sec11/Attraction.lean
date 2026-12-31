module

public import KPZ.Statements.Sec11.Limit

/-! # Confinement and exact attraction in a strong limit -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ

/-- **Lemma 11.14.** For each integer `k ≥ 1` there
are `C,n_k` and for `n ≥ n_k` a bad event with probability at most `Cn⁻²`.
Outside it, for `n ≤ T ≤ 2n`, `(t,x) ∈ E_k` and `[f]_n ≤ 2`, the maximum defining
the solution is attained and every maximiser has norm at most
`Cn(√[f]_n+n^(-1/25))`. Also `[h_{-n}]_n ≤ n^(-2/25)`.

The proof permits real `n`. The seminorm is extended, and its real conversion is used only
after the bound `[f]_n ≤ 2`. Strict time order and measurable bad events are explicit. -/
def strong_limit_slow_maximizers.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∀ k : ℕ, 1 ≤ k → ∃ C nₖ : ℝ, 0 < C ∧ (k : ℝ) < nₖ ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∀ n ≥ nₖ, ∃ B : Set Ω, MeasurableSet B ∧
      P B ≤ ENNReal.ofReal (C * n ^ (-2 : ℝ)) ∧
      ∀ ω ∉ B,
        initialGrowth (limitHeightSlice (Z ω).2 (-n)) n ≤
          ENNReal.ofReal (n ^ (-2 / 25 : ℝ)) ∧
        ∀ (T : ℝ) (z : ℝ × Plane) (f : C(Plane, ℝ)), n ≤ T → T ≤ 2 * n →
          z ∈ observationBox k → initialGrowth f n ≤ 2 →
          ∃ (ht : -T < z.1) (a : ℝ),
            IsAttainedMax (fun y => f y + landscapeValue (Z ω).1 (-T) z.1 ht y z.2) a ∧
            ∀ y, f y + landscapeValue (Z ω).1 (-T) z.1 ht y z.2 = a →
              ‖y‖ ≤ C * n * (Real.sqrt (initialGrowth f n).toReal + n ^ (-1 / 25 : ℝ))

/-- **Lemma 11.15.** For integer `k ≥ 1`, increasing
events `Ω_S` have complement probability at most `CS^-c`. On `Ω_S`, attraction holds on
`E_k` for all `T ≥ S` and every initial height with the quantitative growth envelope.
It also holds for all large `T` for any family `f_T` with `[f_T]_T → 0`.

The event family is indexed by positive `S`. Events are measurable in the completion,
as in Section 11.4. Both clauses include attainment and valid
time domains. The eventual quantifier is inside the sample and family quantifiers. -/
def strong_limit_attracts_moving_heights.Stmt : Prop :=
  ∀ (η : Mollifier) (Cw δ cStar G : ℝ), 1 ≤ Cw → HasUniformGrowthBounds η Cw δ cStar G →
  ∀ k : ℕ, 1 ≤ k → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
    ∃ good : Set.Ioi (0 : ℝ) → Set Ω, Monotone good ∧
      ∀ S, NullMeasurableSet (good S) P ∧
        P (good S)ᶜ ≤ ENNReal.ofReal (C * (S : ℝ) ^ (-c)) ∧
        ∀ ω ∈ good S,
          (∀ T : ℝ, (S : ℝ) ≤ T → ∀ f : C(Plane, ℝ), HasAttractionGrowth T f →
            AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T f) ∧
          ∀ f : ℝ → C(Plane, ℝ),
            Tendsto (fun T => initialGrowth (f T) T) atTop (𝓝 0) →
            ∀ᶠ T in atTop, AttractsOn (Z ω).1 (Z ω).2 (observationBox k) T (f T)

/-- **Lemma 11.16.** Almost surely the difference of the
flat-start maxima converges for every `(t,x)` to `h_t(x)`. There is a measurable map of the
full two-ended field to the height, the same for every strong limit.

The maxima are made explicit through eventual attainment. The reconstruction map quantifier
precedes the model parameters, as in the actual construction. -/
def strong_limit_height_reconstruction.Stmt : Prop :=
  ∃ F : Landscape → LimitHeight, Measurable F ∧
    ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      (∀ᵐ ω ∂P, F (Z ω).1 = (Z ω).2) ∧
      ∀ᵐ ω ∂P, ∀ t x,
        (∀ᶠ T in atTop, ∃ (ht : -T < t) (h0 : -T < 0) (a b : ℝ),
          IsAttainedMax (fun y => landscapeValue (Z ω).1 (-T) t ht y x) a ∧
          IsAttainedMax (fun y => landscapeValue (Z ω).1 (-T) 0 h0 y 0) b) ∧
        Tendsto (flatHeight (Z ω).1 t x) atTop (𝓝 ((Z ω).2 (t, x)))

end KPZ

module

public import KPZ.Statements.Strong.TheoremC
public import KPZ.Statements.Sec11.Attraction

/-!
# Paper 2, Lemma 10.4: the stationary height from a flat start, with eventual equality

Source: `paper-strong/sections/10-uniqueness.tex:249–255` (`l.flat`), proof at `:257–268`.

Draft-4 Lemma 11.16 (`strong_limit_height_reconstruction`) has the limit, the eventual attainment
of the two maxima and the measurable map. Paper 2 adds: "and the expression in the limit is equal
to `h_t(x)` for all large `T`". This file states the lemma with that clause.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace KPZ.Strong

/-- **Lemma 10.4 of paper 2** (The stationary height from a flat start), for strong limits in a
window `𝔉_±(Cw)`.

`paper-strong/sections/10-uniqueness.tex:249–255`: "Almost surely, for all `(t,x) ∈ ℝ × ℝ²`,
`h_t(x) = lim_{T→∞} (max_y 𝓛_{-T,t}(y,x) − max_y 𝓛_{-T,0}(y,0))` (e.uniqueness.flat), and the
expression in the limit is equal to `h_t(x)` for all large `T`. There is a measurable map
`K ↦ h[K]`, from the continuous functions `K_{s,t}(y,x)` of `s < t` and `y, x ∈ ℝ²` to the
continuous functions of `(t,x) ∈ ℝ × ℝ²`, both with the topology of locally uniform convergence,
which is the same for all strong limits and satisfies `h[𝓛] = h` almost surely."

Lean form. As in Lemma 11.16 of the combined paper: the map is `F`, chosen before the parameters; the
expression is `flatHeight 𝓛 t x T` (the difference of the two suprema), and the maxima are made
explicit by their eventual attainment. The new clause is stated twice: pointwise, as printed
(`∀ t x, ∀ᶠ T, flatHeight 𝓛 t x T = h_t(x)`), and uniformly on every compact set `E`, as in the
proof (`:258`, "with equality for all large `T`, on every compact set"); both almost surely for
all `(t,x)` and all `E` at once. -/
def FlatStartWindow.Stmt : Prop :=
  ∃ F : Landscape → LimitHeight, Measurable F ∧
    ∀ (η : Mollifier) (Cw : ℝ), 1 ≤ Cw →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      (∀ᵐ ω ∂P, F (Z ω).1 = (Z ω).2) ∧
      ∀ᵐ ω ∂P,
        (∀ t x,
          (∀ᶠ T in atTop, ∃ (ht : -T < t) (h0 : -T < 0) (a b : ℝ),
            IsAttainedMax (fun y => landscapeValue (Z ω).1 (-T) t ht y x) a ∧
            IsAttainedMax (fun y => landscapeValue (Z ω).1 (-T) 0 h0 y 0) b) ∧
          Tendsto (flatHeight (Z ω).1 t x) atTop (𝓝 ((Z ω).2 (t, x))) ∧
          ∀ᶠ T in atTop, flatHeight (Z ω).1 t x T = (Z ω).2 (t, x)) ∧
        ∀ E : Set (ℝ × Plane), IsCompact E →
          ∀ᶠ T in atTop, ∀ z ∈ E, flatHeight (Z ω).1 z.1 z.2 T = (Z ω).2 z

/-- **Lemma 10.4 of paper 2**, as printed: for the strong limits of paper 2 (units of `R_*`,
strengths `v ≤ V`, `IsStarStrongLimit`). Same encoding as `FlatStartWindow.Stmt`; the map `F` is
the same for all strong limits and all `V`. -/
def FlatStart.Stmt : Prop :=
  ∃ F : Landscape → LimitHeight, Measurable F ∧
    ∀ (η : Mollifier) (V : ℝ), 0 < V →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStarStrongLimit η V P Z →
      (∀ᵐ ω ∂P, F (Z ω).1 = (Z ω).2) ∧
      ∀ᵐ ω ∂P,
        (∀ t x,
          (∀ᶠ T in atTop, ∃ (ht : -T < t) (h0 : -T < 0) (a b : ℝ),
            IsAttainedMax (fun y => landscapeValue (Z ω).1 (-T) t ht y x) a ∧
            IsAttainedMax (fun y => landscapeValue (Z ω).1 (-T) 0 h0 y 0) b) ∧
          Tendsto (flatHeight (Z ω).1 t x) atTop (𝓝 ((Z ω).2 (t, x))) ∧
          ∀ᶠ T in atTop, flatHeight (Z ω).1 t x T = (Z ω).2 (t, x)) ∧
        ∀ E : Set (ℝ × Plane), IsCompact E →
          ∀ᶠ T in atTop, ∀ z ∈ E, flatHeight (Z ω).1 z.1 z.2 T = (Z ω).2 z

end KPZ.Strong

module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Statements.Field.Reverse
public import SigmaModel.Statements.Mob.Radial

/-! # l.field.increments (L8093–L8143) -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal ContDiff Matrix

namespace SigmaModel

/-- l.field.increments (L8107–L8136), smooth approximation at stiffness
`4 * b / √δ`, with the direct microscopic test below that stiffness.
Use `FieldDirectGradient.Stmt` below the target stiffness. Above it, use
`RegularSetupExists.Stmt`, `MobRadial.Stmt` at accuracy four, `FieldSplit.Stmt`,
`FieldRefinedWeights.Stmt`, `Bg.CellJensen.Stmt` and `FieldTransfer.Stmt`.
The approximant has finite microscopic support and is smooth on the ambient product.
The trace is Borel and the two estimates give finite norms. -/
def FieldShortRefinement.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (A : ℝ), 0 < A → ∀ (p : ℕ), 1 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (f : E2 → ℝ) (V δ : ℝ), IsFieldBV f A V → 0 < δ → δ ≤ 1 →
      let μ := torusLaw β R R n
      ∃ G : (Site R R → Amb n) → Amb n, ContDiff ℝ (⊤ : ℕ∞) G ∧
        eLpNorm (fun q => fieldSpinValue β r B f q - G (ambient q)) (2 * p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * fieldBVSize f V ∧
        eLpNorm (fun q => (fieldGamma (pointTime β r) G G q).trace) (p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (C / Real.sqrt δ) * fieldBVSize f V ^ 2

/-- l.field.increments (L8095–L8098, L8131–L8137). Use
`FieldShortRefinement.Stmt` and `FieldReverse.Stmt` coordinatewise.
`IsLangevin` gives stationarity and measurable evaluations. Integrating the
bounded, compactly supported test gives finite norms for each fixed system. -/
def FieldIncrements.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (A : ℝ), 0 < A → ∀ (p : ℕ), 1 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (f : E2 → ℝ) (V t δ : ℝ), IsFieldBV f A V → 0 ≤ t → 0 < δ → δ ≤ 1 →
      eLpNorm (fun o => fieldSpinValue β r B f (q (((t + δ) * pointTime β r).toNNReal) o) -
        fieldSpinValue β r B f (q ((t * pointTime β r).toNNReal) o)) (2 * p : ℝ≥0∞) P ≤
        ENNReal.ofReal (C * δ ^ (1 / 4 : ℝ)) * fieldBVSize f V

/-- l.field.increments (L8099–L8103, L8139–L8143).
Stop the comparison at the largest cell side at most `r` for the zero-mass test
`f - h * ∫ f`. The remaining cells occupy a bounded number of coarse neighbours.
Use `RegularSetupExists.Stmt` and `LocChords.Stmt` there, `FieldSplit.Stmt` at the finer levels and
`FieldIncrements.Stmt` for replacing the time-dependent anchor by its value at zero.
The translated tests are integrable by `IsFieldBV`. -/
def FieldIncrementValues.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ (T A : ℝ), 0 < T → 0 < A →
    ∀ (p : ℕ), 1 ≤ p → ∃ C M : ℝ, 0 < C ∧ 1 ≤ M ∧
    ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ (f : E2 → ℝ) (V s t : ℝ), IsFieldBV f A V → 0 < s → s ≤ 1 →
      eLpNorm f 1 volume ≤ 1 → fieldBVSize f V ≤ ENNReal.ofReal s⁻¹ →
      t ∈ Set.Icc (0 : ℝ) T →
        eLpNorm (fun o => fieldAnchoredValue β r B h f (fun u => q u o) t) (2 * p : ℝ≥0∞) P ≤
          ENNReal.ofReal (C * (1 + Real.log s⁻¹) ^ (3 / 2 : ℝ))

/-- l.field.increments (L8109–L8113), energy of the original spin average.
Use `Bg.CellJensen.Stmt` on the rescaled microscopic cells. When cells wrap,
weights on a single site are combined before taking the square. A sufficiently
long period ensures no such collision on the test's support. Compact support
and integrability make the function of the spins a finite linear map. -/
def FieldDirectGradient.Stmt : Prop :=
  ∀ (n : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (β r B A : ℝ),
    0 < β → 1 ≤ r → 0 < B → 0 < A → 2 * (A * r + 1) ≤ R →
    ∀ (f : E2 → ℝ) (V : ℝ), IsFieldBV f A V →
      ∃ G : (Site R R → Amb n) →L[ℝ] Amb n,
        (∀ q, G (ambient q) = fieldSpinValue β r B f q) ∧
        ∀ q, Real.sqrt (fieldGamma (pointTime β r) G G q).trace ≤
          C * (Real.sqrt (mobilityScale n β B))⁻¹ * (eLpNorm f 2 volume).toReal

/-- l.field.increments (L8114–L8129), subtract parent average weights once.
This is the refinement error at a scale with a radial comparison on the
ancestors. Use `Bg.CellPoincare.Stmt` and local moment bounds.
The input error fields have finite moments and the weights have finite support. -/
def FieldRefinedWeights.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (p ℓ : ℝ) (L : ℕ), 1 ≤ p → 0 < ℓ → 0 < L →
    ∀ (f : E2 → ℝ) (A V : ℝ), IsFieldBV f A V →
    ∀ (H : (Lattice × (Fin 2 → Fin L)) → Ω → Amb n) (D E : ℝ),
      0 ≤ D → 0 ≤ E →
      (∀ z i, MemLp (H (z, i)) (ENNReal.ofReal p) μ ∧
        eLpNorm (H (z, i)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal D) →
      (∀ z, eLpNorm (fun q => ((L : ℝ) ^ 2)⁻¹ • ∑ i, H (z, i) q)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal E) →
      eLpNorm (fun q => ∑' z : Lattice, ∑ i : Fin 2 → Fin L,
          fieldWeight (ℓ / L) f (fun j => (L : ℤ) * z j + (i j : ℕ)) • H (z, i) q)
          (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal E * eLpNorm f 1 volume + ENNReal.ofReal (C * ℓ * V * D)

end SigmaModel

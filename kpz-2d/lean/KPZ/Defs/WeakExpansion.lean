module

public import KPZ.Statements.Sec05.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Function.Floor

/-! Finite signed measures on the torus and the expansion convention of Section 6. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The representative in the half-open fundamental square, as required for the image of
arbitrary signed measures under π_l (Definition 6.2 and Section 6.5). At l = ∞ this is the
identity. The half-open convention retains possible atoms at the edge. -/
def torusRepresentative (l : ℝ≥0∞) (x : Plane) : Plane :=
  WithLp.toLp 2 fun i => x i - l.toReal * (⌊x i / l.toReal + 1 / 2⌋ : ℝ)

/-- The quotient projection π_l in each position, using the half-open representatives
(Definition 6.2). -/
def projectPositions (l : ℝ≥0∞) {n : ℕ} (X : Fin n → Plane) : Fin n → Plane :=
  fun i => torusRepresentative l (X i)

/-- A signed measure on the chosen representatives of the torus (Definition 6.2). -/
def IsProjectedMeasure (l : ℝ≥0∞) {n : ℕ} (ν : SignedMeasure (Fin n → Plane)) : Prop :=
  ν.map (projectPositions l) = ν

/-- The weighted total variation, including ordinary variation when W = 1
(Definition 6.2 and Section 6.3). -/
def weightedVariation {n : ℕ} (W : (Fin n → Plane) → ℝ) (ν : SignedMeasure (Fin n → Plane)) :
    ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (W X) ∂ν.totalVariation

/-- The torus smoothing schedule with s₀ = 1 + T (Section 6.3). -/
def smoothingSchedule (l : ℝ≥0∞) (T : ℝ) : ℕ → ℝ
  | 0 => 1 + T
  | i + 1 => let s := smoothingSchedule l T i; s + min s (l.toReal ^ 2)

/-- The weight W_i in the smoothing schedule (Section 6.3). -/
def scheduleWeight (l : ℝ≥0∞) (T : ℝ) (i : ℕ) {n : ℕ} (X : Fin n → Plane) : ℝ :=
  1 + (Real.sqrt (min (smoothingSchedule l T i) (l.toReal ^ 2)))⁻¹ *
    ∑ a, torusNorm l (X a)

/-- The truncated series of Definition 6.2.
The predicate for a series consists of three inequalities, stated in
`ExpansionCoefficients` and `ExpansionError`. These can be used for numbers or signed
measures, with the corresponding norm and projection. The family of coefficients in the
theorems is chosen before v and is measurable in the indicated further parameters. -/
def expansionPolynomial {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (k : ℕ) (u : ℝ) (A : ℕ → E) : E :=
  ∑ j ∈ Finset.range (k + 1), u ^ j • A j

/-- Bounds and comparison with the projected limiting coefficients, the last two inequalities
of Definition 6.2. -/
def ExpansionCoefficients {E : Type*} [Sub E] (size : E → ℝ≥0∞)
    (k : ℕ) (C θ d l : ℝ) (A projectedLimit : ℕ → E) : Prop :=
  ∀ j ≤ k, size (A j) ≤ ENNReal.ofReal C ∧
    size (A j - projectedLimit j) ≤ ENNReal.ofReal (C * (d ^ θ + l ^ (-θ)))

/-- The remainder inequality of Definition 6.2. -/
def ExpansionError {E : Type*} [AddCommMonoid E] [SMul ℝ E] [Sub E]
    (size : E → ℝ≥0∞) (k : ℕ) (C u : ℝ) (X : E) (A : ℕ → E) : Prop :=
  size (X - expansionPolynomial k u A) ≤ ENNReal.ofReal (C * u ^ (k + 1))

/-- The integral of a test against the backward free transfer of a signed input measure.
This is the measure-side action of the shared `freeTransfer` (Section 6.3). -/
def IsFreeTransfer (l : ℝ≥0∞) {n : ℕ} (r t : ℝ) (ν ν' : SignedMeasure (Fin n → Plane)) :
    Prop :=
  IsProjectedMeasure l ν' ∧
    ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) →
      ν'.integral f (ContinuousLinearMap.mul ℝ ℝ) =
        ν.integral (freeTransfer l r t f) (ContinuousLinearMap.mul ℝ ℝ)

end KPZ

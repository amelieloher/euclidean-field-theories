module

public import KPZ.Defs.WeakExpansion
public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.ValueAlong

/-! The four groups of maximisers in Definition 6.3 and their conditional sampling. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- Position counts and future powers of Definition 6.3. The order is initial at 1+T,
initial at 1, future 1, future 2. -/
structure ObservationShape where
  /-- Count of initial positions at smoothing time 1+T. -/
  initial : ℕ
  /-- Count of initial positions at smoothing time 1. -/
  initialShort : ℕ
  /-- Count of positions in the first future. -/
  first : ℕ
  /-- Count of positions in the second future. -/
  second : ℕ
  /-- Power of the first height change. -/
  firstPower : ℕ
  /-- Power of the second height change. -/
  secondPower : ℕ

/-- Total number of positions (Definition 6.3). -/
def ObservationShape.positions (a : ObservationShape) : ℕ :=
  a.initial + a.initialShort + a.first + a.second

/-- Size of an observation (Definition 6.3). -/
def ObservationShape.size (a : ObservationShape) : ℕ :=
  a.positions + a.firstPower + a.secondPower

/-- The maximiser supplying a position in the ordered product (Definition 6.3). -/
def ObservationShape.group (a : ObservationShape) (i : Fin a.positions) : Fin 4 :=
  if (i : ℕ) < a.initial then 0 else
    if (i : ℕ) < a.initial + a.initialShort then 1 else
      if (i : ℕ) < a.initial + a.initialShort + a.first then 2 else 3

/-- The free position law in the selected group, lifted to the plane (Definition 6.3). -/
def observationFreeLaw (T : ℝ) (i : Fin 4) : Measure Plane :=
  volume.withDensity fun x => ENNReal.ofReal (heatKernel (if i = 0 then 1 + T else 1) x)

/-- A signed-measure integral is the Mathlib vector integral with real multiplication. -/
abbrev integrateSigned {α : Type*} [MeasurableSpace α] (ν : SignedMeasure α) (f : α → ℝ) : ℝ :=
  ν.integral f (ContinuousLinearMap.mul ℝ ℝ)

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the independent draws used for a sample, before sampling positions
(Definition 6.3). The two noise copies use the same noise process on separate
coordinates of the product. -/
def observationInputLaw (μ : Measure Height) (P : Measure Ω) :
    Measure (Height × (Ω × Ω)) :=
  μ.prod (P.prod P)

/-- The four lifted maximisers in a sample, evaluated on the independent draws
(Definition 6.3). -/
def observationMaximiser (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (T : ℝ) (z : Height × (Ω × Ω)) (i : Fin 4) : Measure Plane :=
  if i = 0 then maximiser (1 + T) z.1 0
  else if i = 1 then maximiser 1 z.1 0
  else maximiser 1 (flow η d v ξ 0 T z.1 (if i = 2 then z.2.1 else z.2.2)) 0

/-- The integral of f against the signed sample S(T) (Definition 6.3). Tests are
periodic in each position, so integrating lifted measures gives the torus integral. -/
def observationSampleIntegral (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (T : ℝ) (a : ObservationShape) (f : (Fin a.positions → Plane) → ℝ)
    (z : Height × (Ω × Ω)) : ℝ :=
  (smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.1) 0 - smoothedHeight (1 + T) z.1 0) ^
    a.firstPower *
  (smoothedHeight 1 (flow η d v ξ 0 T z.1 z.2.2) 0 - smoothedHeight (1 + T) z.1 0) ^
    a.secondPower *
  ∫ X, f X ∂Measure.pi (fun i => observationMaximiser η d v ξ T z (a.group i))

/-- The observation O(T) is the measure representing the expectations of the sample
integrals (Definition 6.3).
Tests of norm at most one determine it, including at zero positions. The integrability
clause ensures the sample expectation has its probabilistic meaning. -/
def IsObservation (η : Mollifier) (d v : ℝ) (μ : Measure Height)
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)
    (T : ℝ) (a : ObservationShape) (ν : SignedMeasure (Fin a.positions → Plane)) : Prop :=
  IsProjectedMeasure l ν ∧
    ∀ f : (Fin a.positions → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) →
      Integrable (observationSampleIntegral η d v ξ T a f) (observationInputLaw μ P) ∧
      integrateSigned ν f = ∫ z, observationSampleIntegral η d v ξ T a f z
        ∂observationInputLaw μ P

/-- The free observation's test integral (Definition 6.3). In particular zero
powers of a vanishing height increment contribute one. -/
def observationFreeIntegral (l : ℝ≥0∞) (T : ℝ) (a : ObservationShape)
    (f : (Fin a.positions → Plane) → ℝ) : ℝ :=
  (0 : ℝ) ^ a.firstPower * (0 : ℝ) ^ a.secondPower *
    ∫ X, f X ∂(Measure.pi (fun i => observationFreeLaw T (a.group i))).map (projectPositions l)

end KPZ

module

public import KPZ.Statements.Sec11.Limit
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The limit evolution and invariant laws modulo constants -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ

/-- The linear height of slope `e`. -/
def linearHeight (e : Plane) : Height :=
  ⟨fun x => ⟪e, x⟫_ℝ, by fun_prop⟩

/-- The centered update `sup_y(f(y)+K(y,x))` minus its value at zero
(Theorem C), with both finiteness and attainment explicit. -/
def IsCenteredMaxUpdate (K : KernelSlice) (f g : Height) : Prop :=
  g 0 = 0 ∧ ∃ a : ℝ, ∀ x, IsAttainedMax (fun y => f y + K (y, x)) (g x + a)

/-- An invariant law for the one-unit limit transition, on normalized heights in the specified
growth class (Theorem C).
The input law and the kernel slice law are sampled independently on their product. A measurable
version of the update represents the maxima almost surely and preserves the law. This definition
does not assign a real value to an infinite supremum. -/
def IsLimitInvariantLaw (κ : Measure KernelSlice) (admissible : Height → Prop)
    (μ : Measure Height) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ f ∂μ, f 0 = 0 ∧ admissible f) ∧
  ∃ U : KernelSlice × Height → Height, Measurable U ∧
    (∀ᵐ z ∂κ.prod μ, IsCenteredMaxUpdate z.1 z.2 (U z)) ∧ (κ.prod μ).map U = μ

/-- The law of the transition on `[0,1]` used in the invariant law clauses
(Theorem C). -/
def limitUnitLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : Ω → Landscape × LimitHeight) : Measure KernelSlice :=
  P.map (fun ω => kernelSlice (Z ω).1 ⟨(0, 1), zero_lt_one⟩)

/-- The flat-start limit at all observation points, with the defining maxima attained for every
large enough (T) at each observation point. -/
def IsFlatLimit (L : Landscape) (h : LimitHeight) : Prop :=
  ∀ t x,
    (∀ᶠ T in Filter.atTop, ∃ (ht : -T < t) (h0 : -T < 0) (a b : ℝ),
      IsAttainedMax (fun y => landscapeValue L (-T) t ht y x) a ∧
      IsAttainedMax (fun y => landscapeValue L (-T) 0 h0 y 0) b) ∧
    Filter.Tendsto (flatHeight L t x) Filter.atTop (nhds (h (t, x)))

/-- The almost sure pathwise clause of Theorem C, also used in the statement for every slope. -/
def AttractsSublinearPerturbations (L : Landscape) (h : LimitHeight) (e : Plane) : Prop :=
  ∀ E : Set (ℝ × Plane), IsCompact E →
    ∀ f : Height, IsSublinear (f - linearHeight e) →
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ≥ T₀, AttractsOn L h E T f

end KPZ

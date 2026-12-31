module

public import KPZ.Statements.Sec11.PrelimitKernel
public import KPZ.Defs.StationaryLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Strong limits and convergence on finite lists of time slices -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace KPZ

variable {η : Mollifier} {Cw : ℝ}

/-- The prelimit data for one equation of (3.6), with the two-sided solution in
Section 3.2 as part of the data. It exists by `Foundations.StationarySolution`. -/
structure StationaryScale (η : Mollifier) (Cw : ℝ) extends KernelScale Cw where
  /-- The stationary solution before anchoring and scaling. -/
  H : ℝ → Ω → Height
  /-- The standing hypothesis of stationarity modulo constants. -/
  stationary : IsStationarySolution η d v ξ P H
  /-- The stationary law of the normalized torus height, supplied explicitly. -/
  μ : Measure Height
  /-- This law satisfies the stationary-law characterization. -/
  stationaryMeasure : IsStationaryLaw η d v side μ
  /-- The centered stationary height has this law at every time. -/
  heightLaw : ∀ t, P.map (fun ω => center side (H t ω)) = μ

/-- Turn the spatial slice of `𝓛^T` into an element of the compact-open space
(Step 2 of the proof of Theorem 11.1). The continuity branch always applies on `T(t-s) ≥ 2` by
`TwoEndedConvex`. In a fixed finite list the time-duration guard holds eventually. -/
def KernelScale.continuousSlice (S : KernelScale Cw) (η : Mollifier) (st : OrderedTimes)
    (ω : S.Ω) : KernelSlice :=
  open Classical in
  if 2 ≤ S.T * (st.1.2 - st.1.1) then
    let f := fun z : Plane × Plane => S.landscape η st.1.1 st.1.2 z.1 z.2 ω
    if hf : Continuous f then ⟨f, hf⟩ else 0
  else 0

/-- The spatial slice `h^T_t` in (3.7) (Section 3.2).
The continuous branch applies almost surely by periodicity and heat smoothing. -/
def StationaryScale.heightSlice (S : StationaryScale η Cw) (t : ℝ)
    (ω : S.toKernelScale.Ω) : Height :=
  toHeight fun x =>
    (smoothedHeight 1 (S.H (S.T * t) ω) (S.toKernelScale.radius η • x) -
      smoothedHeight 1 (S.H 0 ω) 0 -
        velocity η S.d S.v S.Pp S.ξp * (S.T * t)) / S.toKernelScale.size η S.T

/-- Convergence jointly at finite lists of time pairs and single times, locally uniformly in
space (Section 3.2, Step 2 of the proof of Theorem 11.1). The two lists have independent lengths.
The law of a prelimit coordinate is the law on that equation's own probability space. -/
def StrongLimitAlong {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) (S : ℕ → StationaryScale η Cw) : Prop :=
  IsJointScaling η (fun n => (S n).toKernelScale) ∧ Measurable Z ∧
  ∀ (k m : ℕ) (times : Fin k → OrderedTimes) (heightTimes : Fin m → ℝ),
    TendstoInDistribution
      (fun n (ω : (S n).toKernelScale.Ω) =>
        ((fun i => (S n).toKernelScale.continuousSlice η (times i) ω),
          fun j => (S n).heightSlice (heightTimes j) ω)) atTop
      (fun ω => ((fun i => kernelSlice (Z ω).1 (times i)),
        fun j => limitHeightSlice (Z ω).2 (heightTimes j)))
      (fun n => (S n).toKernelScale.P) P

/-- A strong limit is a measurable pair of continuous fields with a joint finite-list limit law
along some sequence (3.6) (Sections 3.2 and 11).
The normalisation `h₀(0)=0` follows from the prelimit and is stated in Theorem 11.1. -/
def IsStrongLimit (η : Mollifier) (Cw : ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Landscape × LimitHeight) : Prop :=
  ∃ S : ℕ → StationaryScale η Cw, StrongLimitAlong P Z S

/-- The size `q(r) = sd[𝓛_{0,r}(0,0)]` (Section 11.2). The argument `r` is positive.
Proposition 11.3 provides the square integrability needed for the real variance. -/
def limitSize {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (L : Ω → Landscape)
    (r : ℝ) (hr : 0 < r) : ℝ :=
  Real.sqrt (variance (fun ω => landscapeValue (L ω) 0 r hr 0 0) P)

/-- Read a limit in units of duration `r` and size `q` (Proposition 11.3). -/
def rescaleLimit (r q : ℝ) (hr : 0 < r) (Z : Landscape × LimitHeight) :
    Landscape × LimitHeight :=
  (q⁻¹ • Z.1.comp
    ⟨fun z => (⟨(r * z.1.1.1, r * z.1.1.2), mul_lt_mul_of_pos_left z.1.2 hr⟩,
      (Real.sqrt (r * q) • z.2.1, Real.sqrt (r * q) • z.2.2)), by fun_prop⟩,
   q⁻¹ • Z.2.comp ⟨fun z => (r * z.1, Real.sqrt (r * q) • z.2), by fun_prop⟩)

/-- Translate a limit in time and space and reanchor its height (Theorem 11.1). -/
def translateLimit (a : ℝ) (b : Plane) (Z : Landscape × LimitHeight) :
    Landscape × LimitHeight :=
  (Z.1.comp
    ⟨fun z => (⟨(z.1.1.1 + a, z.1.1.2 + a), add_lt_add_left z.1.2 a⟩,
      (z.2.1 + b, z.2.2 + b)), by fun_prop⟩,
   Z.2.comp ⟨fun z => (z.1 + a, z.2 + b), by fun_prop⟩ -
     ContinuousMap.const (ℝ × Plane) (Z.2 (a, b)))

/-- The shear `𝓛^e`. Invariance of this map is equivalent to
invariance of the gain under adding `se, te` to the two endpoints, since `e` is arbitrary. -/
def shearLandscape (e : Plane) (L : Landscape) : Landscape :=
  L.comp ⟨fun z => (z.1, (z.2.1 - z.1.1.1 • e, z.2.2 - z.1.1.2 • e)), by fun_prop⟩ +
    ⟨fun z => -⟪e, z.2.2 - z.2.1⟫_ℝ + (‖e‖ ^ 2 / 2) * (z.1.1.2 - z.1.1.1),
      by fun_prop⟩

/-- Undo the shear of the height. -/
def slopeHeight (e : Plane) (h : LimitHeight) : LimitHeight :=
  h.comp ⟨fun z => (z.1, z.2 + z.1 • e), by fun_prop⟩ +
    ⟨fun z => ⟪e, z.2⟫_ℝ + (‖e‖ ^ 2 / 2) * z.1, by fun_prop⟩

/-- The sigma field generated by all the two-ended slices with times in `I`
(Section 11.1; Theorem 11.1). -/
@[instance_reducible]
def landscapeSigma {Ω : Type} (L : Ω → Landscape) (I : Set ℝ) : MeasurableSpace Ω :=
  ⨆ st : {st : OrderedTimes // st.1.1 ∈ I ∧ st.1.2 ∈ I},
    MeasurableSpace.comap (fun ω => kernelSlice (L ω) st.1) inferInstance

/-- The stationary spatial moment weight (Step 1 of the proof of Theorem 11.1; Proposition 11.3). -/
def weightedHeight (f : Plane → ℝ) : ℝ≥0∞ :=
  ⨆ x : Plane, ENNReal.ofReal (|f x| / (1 + ‖x‖) ^ (9 / 10 : ℝ))

end KPZ

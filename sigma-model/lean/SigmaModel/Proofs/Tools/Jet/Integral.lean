module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth

/-!
These lemmas bound jets of parameter integrals by integrated section bounds
(L1507–L1514, L2754–L2760, L3958–L3979).
Use `Bg.ParametricIntegralJet.proof` for the derivative identities and
`LocDerivative.compact_integral` for globally smooth compositions over compact spaces.
-/

public section

namespace SigmaModel.Tools

open MeasureTheory Set Filter LiftFlatScore

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace Ω]

/-- A local integrable jet envelope allows a sharper integrated bound at the point itself. -/
theorem jetAt_integral_of_bound_at {μ : Measure Ω} {r : ℕ} {U : Set E}
    {f : E → Ω → F} {B C : Ω → ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hB : Integrable B μ) (hC : Integrable C μ)
    (hm : ∀ y ∈ U, ∀ j ≤ r, AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ j (f · z) y) μ)
    (h : ∀ᵐ z ∂μ, ∀ y ∈ U, JetAt r (f · z) y (B z))
    (hp : ∀ᵐ z ∂μ, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f · z) x‖ ≤ C z) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x (∫ z, C z ∂μ) := by
  have h' : ∀ᵐ z ∂μ, ContDiffOn ℝ r (f · z) U ∧
      ∀ y ∈ U, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f · z) y‖ ≤ B z :=
    h.mono fun z hz => ⟨fun y hy => (hz y hy).smooth.contDiffWithinAt,
      fun y hy => (hz y hy).norm_le⟩
  have hi := Bg.ParametricIntegralJet.proof μ r U f B hU hB hm h'
  refine ⟨hi.1.contDiffAt (hU.mem_nhds hx), fun j hj => ?_⟩
  rw [((hi.2 x hx).1 j hj).2]
  exact norm_integral_le_of_norm_le hC (hp.mono fun _ hz => hz j hj)

/-- Pointwise jet bounds integrate under a common integrable envelope on an open set. -/
theorem jetAt_integral {μ : Measure Ω} {r : ℕ} {U : Set E}
    {f : E → Ω → F} {B : Ω → ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hB : Integrable B μ)
    (hm : ∀ y ∈ U, ∀ j ≤ r, AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ j (f · z) y) μ)
    (h : ∀ᵐ z ∂μ, ∀ y ∈ U, JetAt r (f · z) y (B z)) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x (∫ z, B z ∂μ) :=
  jetAt_integral_of_bound_at hU hx hB hB hm h (h.mono fun _ hz => (hz x hx).norm_le)

/-- Use a sharper pointwise envelope and finite dimensional section measurability together. -/
theorem jetAt_integral_of_measurable_of_bound_at [FiniteDimensional ℝ E]
    {μ : Measure Ω} {r : ℕ} {U : Set E}
    {f : E → Ω → F} {B C : Ω → ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hB : Integrable B μ) (hC : Integrable C μ)
    (hm : ∀ y ∈ U, AEStronglyMeasurable (f y) μ)
    (h : ∀ᵐ z ∂μ, ∀ y ∈ U, JetAt r (f · z) y (B z))
    (hp : ∀ᵐ z ∂μ, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (f · z) x‖ ≤ C z) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x (∫ z, C z ∂μ) := by
  have hs : ∀ᵐ z ∂μ, ContDiffOn ℝ r (f · z) U :=
    h.mono fun _ hz y hy => (hz y hy).smooth.contDiffWithinAt
  exact jetAt_integral_of_bound_at hU hx hB hC
    (Bg.IteratedFDerivMeasurable.proof μ r U f hU hm hs) h hp

/-- In finite dimension it suffices to check measurability of the original sections. -/
theorem jetAt_integral_of_measurable [FiniteDimensional ℝ E]
    {μ : Measure Ω} {r : ℕ} {U : Set E}
    {f : E → Ω → F} {B : Ω → ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hB : Integrable B μ)
    (hm : ∀ y ∈ U, AEStronglyMeasurable (f y) μ)
    (h : ∀ᵐ z ∂μ, ∀ y ∈ U, JetAt r (f · z) y (B z)) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x (∫ z, B z ∂μ) :=
  jetAt_integral_of_measurable_of_bound_at hU hx hB hB hm h (h.mono fun _ hz => (hz x hx).norm_le)

/-- Constant jet bounds on a finite measure space gain only the total mass. -/
theorem jetAt_integral_const {μ : Measure Ω} [IsFiniteMeasure μ] {r : ℕ} {U : Set E}
    {f : E → Ω → F} {A : ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U)
    (hm : ∀ y ∈ U, ∀ j ≤ r, AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ j (f · z) y) μ)
    (h : ∀ᵐ z ∂μ, ∀ y ∈ U, JetAt r (f · z) y A) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x (μ.real univ * A) := by
  simpa only [integral_const, smul_eq_mul] using
    jetAt_integral hU hx (integrable_const A) hm h

/-- Expectation preserves a common jet bound using section measurability in finite dimension. -/
theorem jetAt_integral_prob [FiniteDimensional ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℕ} {U : Set E} {f : E → Ω → F} {A : ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U) (hm : ∀ y ∈ U, AEStronglyMeasurable (f y) μ)
    (h : ∀ᵐ z ∂μ, ∀ y ∈ U, JetAt r (f · z) y A) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x A := by
  simpa only [integral_const, probReal_univ, one_smul] using
    jetAt_integral_of_measurable hU hx (integrable_const A) hm h

/-- On a compact parameter space continuous section jets are measurable for the finite measure. -/
theorem jetAt_integral_compact {μ : Measure Ω} [IsFiniteMeasure μ]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {r : ℕ} {U : Set E} {f : E → Ω → F} {A : ℝ} {x : E}
    (hU : IsOpen U) (hx : x ∈ U)
    (hc : ∀ y ∈ U, ∀ j ≤ r, Continuous (fun z => iteratedFDeriv ℝ j (f · z) y))
    (h : ∀ z, ∀ y ∈ U, JetAt r (f · z) y A) :
    JetAt r (fun y => ∫ z, f y z ∂μ) x (μ.real univ * A) :=
  jetAt_integral_const hU hx (fun y hy j hj => by
    simpa only [Measure.restrict_univ] using
      (hc y hy j hj).continuousOn.aestronglyMeasurable_of_isCompact
        (μ := μ) isCompact_univ MeasurableSet.univ) (Eventually.of_forall h)

end SigmaModel.Tools

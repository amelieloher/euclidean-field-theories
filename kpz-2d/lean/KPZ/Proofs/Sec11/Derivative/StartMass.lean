module

public import KPZ.Statements.Sec11.Derivative
public import KPZ.Statements.PathMass
public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Mass.Representation
import KPZ.Proofs.Foundations.ConditionalSplit.Mass
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Sec08.StationaryRemoval.Laws

/-! # Conversion of a stationary-start path mass to an unnormalized derivative mass

The heat law at the start has density proportional to the exponential of
the starting height times the free heat kernel.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

/-- The nonnormalized mass of paths of the derivative with an additional path factor. -/
@[expose] public noncomputable def initialMass (η : Mollifier) (d v : ℝ)
    {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ)
    (I : Set ℝ) (s u : ℝ) (y : Plane) (H : Ω → Height)
    (G : Path → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (heatKernel (u - s) (y - x)) *
    (∫⁻ X, G X * ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) ∂bridge s u x y) *
      ENNReal.ofReal (Real.exp (H ω x))

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}

/-- The underlying bridge kernel is obtained from the free heat law at the start.
Its normalizing factor is the same for every choice of active times and path factor. -/
public theorem initialMass_eq_pathMass
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {I : Set ℝ} (hI : MeasurableSet I) {s u : ℝ} (hsu : s < u) (y : Plane)
    (H : Ω → Height) (ν : Kernel Ω (Plane × Plane)) (ω : Ω)
    (hν : ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y))
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    initialMass η d v ξ I s u y H G ω =
      ENNReal.ofReal (Real.exp (smoothedHeight (u - s) (H ω) y)) *
        pathMass η d v ξ I s u ν G ω := by
  let f (z : Plane × Plane) := ∫⁻ X, G X *
    ENNReal.ofReal (weight η d v ξ (I ∩ Icc s u) X ω) ∂bridge s u z.1 z.2
  have hf : Measurable f := (Measurability.measurable_inner η hd hv hl hξ hI s u hG).comp
    measurable_prodMk_right
  have hx : Measurable (fun x => f (x, y)) := hf.comp measurable_prodMk_right
  have hy (x : Plane) : Measurable (fun y' => f (x, y')) := hf.comp measurable_prodMk_left
  have hmass : pathMass η d v ξ I s u ν G ω = ∫⁻ x, f (x, y) ∂maximiser (u - s) (H ω) y := by
    change (∫⁻ z, f z ∂ν ω) = _
    rw [hν, lintegral_prod _ hf.aemeasurable]
    apply lintegral_congr
    intro x
    exact lintegral_dirac' _ (hy x)
  rw [hmass, ConditionalSplitProof.start_density_integral (sub_pos.mpr hsu) (H ω) y hx]
  change _ = _ * (_ * initialMass η d v ξ I s u y H G ω)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- With all times up to observation active, the total mass is the exponential of the
smoothed height at the observation time. -/
public theorem ae_initialMass_one {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t b : ℝ} (hst : s < t) (hb : 0 < b)
    (y : Plane) (H : Ω → Height) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) :
    ∀ᵐ ω ∂P, initialMass η d v ξ (Icc s t) s (t + b) y H 1 ω =
      ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ s t (H ω) ω) y)) := by
  have hformula : ∀ᵐ ω ∂P, ∀ g : Height, IsPeriodic l g →
      (∫⁻ x, transitionKernel η d v ξ (Icc s t) s (t + b) x y ω *
        ENNReal.ofReal (Real.exp (g x))) =
        ENNReal.ofReal (Real.exp (smoothedHeight b (flow η d v ξ s t g ω) y)) :=
    FlowMassProof.ae_smoothed_flow_exp (η := η) flowBasic hd hv hdl hlt hξ hst hb y
  filter_upwards [hformula, hper] with ω hω hHp
  rw [← hω (H ω) hHp]
  simp only [initialMass, transitionKernel, Pi.one_apply, one_mul]

end KPZ.DerivativeProof

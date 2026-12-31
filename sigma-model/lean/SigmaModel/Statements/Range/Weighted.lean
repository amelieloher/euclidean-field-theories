module

public import SigmaModel.Statements.Range.Spectral
public import SigmaModel.Statements.Point.RangeHeat

/-!
# p.range.weight, c.range.heat, t.range/upper
P2:L6567–6611, L6544–6560 (heat proof of the two upper bounds).

The weighted norm retains its extended-real value on the plane. The
radius is a function of labels, so the same interpolation applies to finite
conditional laws using the ambient distance.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

variable {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {n : ℕ} {μ : Measure (Config ι n)}

/-- P2:L6570, the integrand as an extended-real squared norm. -/
noncomputable def relaxWeightedEnergy (r : ι → ℕ) (c h ell v : ℝ)
    (U : ℝ → FormL2 μ) (t : ℝ) : ℝ≥0∞ :=
  rangeWeightedNorm (fun x => Real.exp (c * h * t / 2 +
    c * (r x : ℝ) / (2 * ell) - v * t)) (U t) ^ 2

/-- The common finite estimate from P1:L7452 and L7490–7491.
For the torus use RangeHeatOffSupport with full site set and the
normalizing log density, and exp α−1 ≤ (exp 1)α on [0,1]. -/
def RelaxModelOffSupport.Stmt : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n R : ℕ), 3 ≤ n → (R = 0 ∨ 3 ≤ R) →
    ∀ β : ℝ, 0 < β → ∀ (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ A : Finset (Site R R), ∀ f : FunL2 μ,
    RangeSupported A f → ∀ U, IsRelaxHeatOrbit f U →
    ∀ α t : ℝ, 0 ≤ α → α ≤ 1 → 0 < t →
      rangeWeightedNorm (fun x => rangeWeight A α x - 1) (U t) ^ 2 ≤
        ENNReal.ofReal (K * β * α ^ 2 *
          Real.exp (K * β * α ^ 2 * t) * ‖f‖ ^ 2)

/-- p.range.weight, P2:L6567–6586. The energy and off-support premises
are respectively RelaxSpectralEnergy and P1 p.range.heat (including
finite conditional laws). The numerical constants depend only on K.
The finite bound and measurability are explicit, including on the plane. -/
def RelaxHeatWeight.Stmt : Prop :=
  ∀ K : ℝ, 0 < K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) (μ : Measure (Config ι n)) (β g v : ℝ), 0 < β → 0 ≤ g → g ≤ β →
    0 ≤ v → 0 < g + v → ∀ (r : ι → ℕ) (f : FunL2 μ) (U : ℝ → FormL2 μ),
      IsRelaxHeatOrbit f U →
      (∀ α t : ℝ, 0 ≤ α → α ≤ 1 → 0 < t →
        rangeWeightedNorm (fun x => Real.exp (α * r x) - 1) (U t) ^ 2 ≤
          ENNReal.ofReal (K * β * α ^ 2 *
            Real.exp (K * β * α ^ 2 * t) * ‖f‖ ^ 2)) →
      (let E := fun t => ‖U t‖ ^ 2
       IntegrableOn E (Set.Ioi 0) ∧ (∫ t in Set.Ioi 0, E t) ≤ ‖f‖ ^ 2 / 2) →
      (let E := fun t => Real.exp ((g + v) * t) *
          ‖(Real.exp (-v * t) : ℂ) • U t‖ ^ 2
       IntegrableOn E (Set.Ioi 0) ∧ (∫ t in Set.Ioi 0, E t) ≤ ‖f‖ ^ 2) →
      let E := relaxWeightedEnergy r c (g + v) (relaxHeatLength β g v) v U
      AEMeasurable E (volume.restrict (Set.Ioi 0)) ∧
        (∫⁻ t in Set.Ioi (0 : ℝ), E t) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2)

/-- c.range.heat, P2:L6596–6611. Abstract radius version; triangle
inequality supplies the separation premise for two nonempty supports.
The factor 2 is from the change of time t=2u. -/
def RelaxHeatCross.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) (c C h ell v : ℝ),
    0 < c → 0 < C → 0 < h → 0 < ell → 0 ≤ v →
    ∀ (r r' : ι → ℕ) (F G : FunL2 μ) (U V : ℝ → FormL2 μ),
      IsRelaxHeatOrbit F U → IsRelaxHeatOrbit G V →
      (∫⁻ t in Set.Ioi (0 : ℝ), relaxWeightedEnergy r c h ell v U t) ≤
        ENNReal.ofReal (C * ‖F‖ ^ 2) →
      (∫⁻ t in Set.Ioi (0 : ℝ), relaxWeightedEnergy r' c h ell v V t) ≤
        ENNReal.ofReal (C * ‖G‖ ^ 2) →
      ∀ (s S : ℝ), 0 ≤ S → 0 ≤ s → (∀ x, s ≤ (r x : ℝ) + r' x) →
      let H := fun t => Real.exp (-v * t) * ‖⟪V (t / 2), U (t / 2)⟫_ℂ‖
      IntegrableOn H (Set.Ioi S) ∧
      (∫ t in Set.Ioi S, H t) ≤
        2 * C * Real.exp (-(c * s / (2 * ell)) - c * h * S / 2) * ‖F‖ * ‖G‖

/-- u.range.heat-inverse, alternative component upper bound at P2:L6554.
Cauchy–Schwarz in time with the reciprocal time weight gives 1/√(c h).
This uses the linear continuous restriction operator on the L² classes. -/
def RelaxHeatComponent.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) (c C h ell v : ℝ),
    0 < c → 0 < C → 0 < h → 0 < ell → 0 ≤ v →
    ∀ (r : ι → ℕ) (F : FunL2 μ) (U : ℝ → FormL2 μ),
      IsRelaxHeatOrbit F U →
      (∫⁻ t in Set.Ioi (0 : ℝ), relaxWeightedEnergy r c h ell v U t) ≤
        ENNReal.ofReal (C * ‖F‖ ^ 2) →
      IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • U t) (Set.Ioi 0) →
      ∀ (A : Finset ι) (s : ℝ), 0 ≤ s → (∀ x ∈ A, s ≤ r x) →
      √h * ‖formRestrict A (∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-v * t) : ℂ) • U t)‖ ≤
        √(C / c) * Real.exp (-(c * s / (2 * ell))) * ‖F‖

end SigmaModel

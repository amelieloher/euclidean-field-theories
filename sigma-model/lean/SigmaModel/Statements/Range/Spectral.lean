module

public import SigmaModel.Defs.Range.Heat
public import SigmaModel.Statements.Model.Semigroup

/-!
# b.graph-shift, u.range.gap-support, u.range.scalar,
# u.range.heat-energy, u.range.heat-derivative, u.range.heat-inverse
P2:L6351–6354, L6445–6450, L6545–6549, L6576–6579, L6589–6593.

Scalar closed-graph calculus suffices in both laws, also at shift zero.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SigmaModel

open Bg.Spectrum

/-- From P2:L6351 and L6576: a positive gap excludes [0,g) on centred
functions. The constants are in the kernel; apply the form energy bound
to spectral truncations strictly below g. -/
def RelaxGapSupport.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ],
    ∀ P, IsFormCalculus (gradGraph μ) P →
    ∀ g : ℝ, 0 < g → ENNReal.ofReal g ≤ gap μ →
      ∀ f : FunL2 μ, (∫ q, f q ∂μ) = 0 →
        RelaxSpectralSupport P g f

/-- b.graph-shift, P2:L6485–6489. Positive spectral support allows the
cut-off inverse at zero. This is the weak scalar equation, for all L² data. -/
def RelaxShiftedGraph.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ],
    ∀ P, IsFormCalculus (gradGraph μ) P →
    ∀ (g v : ℝ), 0 ≤ g → 0 ≤ v → 0 < g + v →
    ∀ f : FunL2 μ, RelaxSpectralSupport P g f →
      ∃ (u : FunL2 μ) (X : FormL2 μ),
        u = P (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) f ∧
        WithLp.toLp 2 (u, X) ∈ gradGraph μ ∧
        Bg.GraphAdjoint (gradGraph μ) X (f - (v : ℂ) • u)

/-- u.range.scalar, P2:L6351–6354. For the gradient inverse,
existence and uniqueness hold also for uncentred form-domain data.
The proof uses a graph argument. -/
def RelaxInverseExists.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ],
    IsClosedGraph (gradGraph μ) → ∀ g : ℝ, 0 < g → ENNReal.ofReal g ≤ gap μ →
    ∀ v : ℝ, 0 ≤ v → ∀ F ∈ gradGraph μ,
      ∃! X, IsGradientInverse μ v F.snd X

/-- Scalar pairing at every allowed shift, P2:L6353, L6462–6475.
The positive-shift integral is integrable even for uncentred inputs. -/
def RelaxScalarPairing.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ],
    IsClosedGraph (gradGraph μ) → ∀ g : ℝ, 0 < g → ENNReal.ofReal g ≤ gap μ →
    ∀ v : ℝ, 0 ≤ v → ∀ (F G : WithLp 2 (FunL2 μ × FormL2 μ)),
      F ∈ gradGraph μ → G ∈ gradGraph μ →
      (0 < v → IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) *
        ⟪G.fst, heat μ t F.fst⟫_ℂ) (Set.Ioi 0)) ∧
      ∀ X, IsGradientInverse μ v F.snd X →
        ⟪G.snd, X⟫_ℂ = relaxScalarPairing v G.fst F.fst

/-- x.range.heat-orbit, P2:L837, L6589. Smoothing at positive times
and the semigroup law give continuity in the form norm away from zero. -/
def RelaxHeatOrbit.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)), IsClosedGraph (gradGraph μ) →
    ∀ f : FunL2 μ, ∃ U, IsRelaxHeatOrbit f U

/-- u.range.heat-energy, P2:L6576–6579. On the cutoff spectrum the
time integral of the energy has multiplier r/(2r+2v-(g+v)) ≤ 1. -/
def RelaxSpectralEnergy.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ),
    IsFormCalculus (gradGraph μ) P → (∀ t, heat μ t = Bg.Spectrum.heat P t) →
    ∀ (g v : ℝ), 0 ≤ g → 0 ≤ v → 0 < g + v →
    ∀ (f : FunL2 μ) (U : ℝ → FormL2 μ), RelaxSpectralSupport P g f →
      IsRelaxHeatOrbit f U →
      let E := fun t => Real.exp ((g + v) * t) *
        ‖(Real.exp (-v * t) : ℂ) • U t‖ ^ 2
      IntegrableOn E (Set.Ioi 0) ∧ (∫ t in Set.Ioi 0, E t) ≤ ‖f‖ ^ 2

/-- u.range.heat-derivative, P2:L6445–6450, L6589–6593.
The cutoff support identifies the Laplace tail at time S with the bounded
multiplier r/(r+v), extended by zero below g. -/
def RelaxHeatPairingTail.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ),
    IsFormCalculus (gradGraph μ) P → (∀ t, heat μ t = Bg.Spectrum.heat P t) →
    ∀ (g v : ℝ), 0 ≤ g → 0 ≤ v → 0 < g + v →
    ∀ (F G : FunL2 μ) (U V : ℝ → FormL2 μ),
      RelaxSpectralSupport P g F → IsRelaxHeatOrbit F U → IsRelaxHeatOrbit G V →
      ∀ S : ℝ, 0 ≤ S →
      let H := fun t => (Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ
      IntegrableOn H (Set.Ioi S) ∧
      (∫ t in Set.Ioi S, H t) =
        (Real.exp (-v * S) : ℂ) * ⟪G,
          P (fun r => if g ≤ (r : ℝ) then (r : ℝ) / ((r : ℝ) + v) else 0)
            (heat μ S F)⟫_ℂ ∧
      ‖∫ t in Set.Ioi S, H t‖ ≤ ‖G‖ * ‖heat μ S F‖

/-- u.range.heat-inverse, P2:L6549 and L6589–6593. The integral of
the gradient orbit equals the inverse and the split-time integral
equals its pairing. Positive spectral support follows from the gap. -/
def RelaxHeatInverse.Stmt : Prop :=
  ∀ (ι : Type) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ],
    IsClosedGraph (gradGraph μ) → ∀ g : ℝ, 0 < g → ENNReal.ofReal g ≤ gap μ →
    ∀ v : ℝ, 0 ≤ v → ∀ (F G : WithLp 2 (FunL2 μ × FormL2 μ)),
      F ∈ gradGraph μ → G ∈ gradGraph μ → (∫ q, F.fst q ∂μ) = 0 →
      ∀ (U V : ℝ → FormL2 μ), IsRelaxHeatOrbit F.fst U → IsRelaxHeatOrbit G.fst V →
      ∀ X, IsGradientInverse μ v F.snd X →
        IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) • U t) (Set.Ioi 0) ∧
        X = (∫ t in Set.Ioi (0 : ℝ), (Real.exp (-v * t) : ℂ) • U t) ∧
        IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) *
          ⟪V (t / 2), U (t / 2)⟫_ℂ) (Set.Ioi 0) ∧
        ⟪G.snd, X⟫_ℂ = ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ

end SigmaModel

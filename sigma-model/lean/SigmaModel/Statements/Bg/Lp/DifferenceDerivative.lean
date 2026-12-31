module

public import SigmaModel.Statements.Bg.Lp.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# b.difference-derivative

`e.lift.offset` uses successive differences of the ordered site rotations at
L4086–L4104. The `r` independent time coordinates compose the flows in the
order of the derivative. The lift and prefix estimates bound the next derivative,
and the density-ratio estimate at L4100 bounds the pushforward at the vertices
by twice the history law. This applies even when several of the rotations act on
one site. The input `B` bounds the specified derivatives on the time cube.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Bg

/-- Approximate an ordered mixed derivative by the signed sum over the time-cube vertices. -/
def DifferenceDerivative.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (p t B : ℝ)
    (ρ : Ω → ℝ) (shift : (Fin r → ℝ) → Ω → Ω),
    1 ≤ p → 0 < t → 0 ≤ B → Measurable ρ → MemLp ρ (ENNReal.ofReal p) μ →
    (∀ a, Measurable (shift a)) →
    (∀ a, (∀ j, a j = 0 ∨ a j = t) → Measure.map (shift a) μ ≤ (2 : ℝ≥0∞) • μ) →
    let F := fun ω a => ρ (shift a ω)
    let e := fun j : Fin r => (Pi.single j (1 : ℝ) : Fin r → ℝ)
    (∀ ω, ContDiff ℝ (r + 1 : ℕ) (F ω)) →
    let D := fun a ω => iteratedFDeriv ℝ r (F ω) a e
    (∀ ω a, a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t) →
      ∀ j, |fderiv ℝ (fun z => D z ω) a (e j)| ≤ B) →
    MemLp (D 0) (ENNReal.ofReal p) μ ∧
      lpNorm (D 0) (ENNReal.ofReal p) μ ≤
        r * B * t + (2 : ℝ) ^ r * (2 : ℝ) ^ p⁻¹ / t ^ r * lpNorm ρ (ENNReal.ofReal p) μ

/-- Pointwise core of `b.difference-derivative`: the mixed derivative against the signed
sum over the vertices of the time cube. -/
def DividedDifference.Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ) (t B : ℝ)
    (f : (Fin r → ℝ) → E), 0 < t → 0 ≤ B → ContDiff ℝ (r + 1 : ℕ) f →
    let e := fun j : Fin r => (Pi.single j (1 : ℝ) : Fin r → ℝ)
    let D := fun a => iteratedFDeriv ℝ r f a e
    (∀ a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t), ∀ j, ‖fderiv ℝ D a (e j)‖ ≤ B) →
    ‖(∑ σ : Fin r → Bool, (∏ j, if σ j then (1 : ℝ) else -1) •
      f (fun j => if σ j then t else 0)) - t ^ r • D 0‖ ≤ r * B * t * t ^ r

end SigmaModel.Bg

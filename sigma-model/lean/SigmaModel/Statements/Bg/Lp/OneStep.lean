module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# b.one-step

`e.field.reverse` at L8087–L8091 needs a short-step even moment in the stationary
law. `b.gauss-completion` uses the fourth moment and the one-step conditional
covariance for the martingale coupling at L8205–L8224. The two-time law is supplied
by the stationary diffusion. The spectral-pairing derivative and the generator
chain rule on powers of a smooth test give `GeneratorPowers`, with drift `-LG`
and energy `Γ(G,G)` in the time units of L219–L226 and L8087.

The covariance is tested against arbitrary measurable weights of the starting state
bounded by one. Pairing against these weights gives the exterior `L¹` error needed
for completion. For two different tests use polarisation. Smoothness on the compact
spin space gives bounded drift and energy, and continuity of the diffusion gives
the vanishing short-time energy oscillation used in the covariance bound.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg.OneStep

/-- A stationary family of two-time laws, diagonal at time zero. -/
structure TwoTimeLaw {E : Type} [MeasurableSpace E] (μ : Measure E)
    (ν : ℝ → Measure (E × E)) : Prop where
  fst : ∀ h, 0 ≤ h → Measure.map Prod.fst (ν h) = μ
  snd : ∀ h, 0 ≤ h → Measure.map Prod.snd (ν h) = μ
  zero : ν 0 = Measure.map (fun x => (x, x)) μ

/-- The two-time pairing derivative, expanded by the generator chain rule.
`a` is the energy density and `b` the signed drift of `G`. -/
def GeneratorPowers {E : Type} [MeasurableSpace E] (ν : ℝ → Measure (E × E))
    (G a b : E → ℝ) (N : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ N → ∀ w : E → ℝ, Measurable w → (∀ x, |w x| ≤ 1) →
    ∀ h, 0 ≤ h →
    HasDerivWithinAt
      (fun t => ∫ z, w z.1 * (G z.2 - G z.1) ^ k ∂ν t)
      (∫ z, w z.1 * ((k : ℝ) * (G z.2 - G z.1) ^ (k - 1) * b z.2 +
        (k : ℝ) * (k - 1 : ℝ) * (G z.2 - G z.1) ^ (k - 2) * a z.2) ∂ν h)
      (Set.Ici 0) h

/-- The single constant depends only on `m`. The drift bound `D` appears in the explicit
remainder. After dividing by `h^m`, the remainder vanishes at zero for each fixed test. -/
def MomentBound : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (ν : ℝ → Measure (E × E)) (G a b : E → ℝ) (K D : ℝ),
      TwoTimeLaw μ ν → Measurable G → Measurable a → Measurable b →
      (∀ x, |G x| ≤ K ∧ 0 ≤ a x ∧ a x ≤ K ∧ |b x| ≤ D) → 0 ≤ D →
      GeneratorPowers ν G a b (2 * m) →
      ∀ h, 0 ≤ h →
        (∫ z, (G z.2 - G z.1) ^ (2 * m) ∂ν h) ≤
          C * h ^ m * (∫ x, a x ^ m ∂μ) + C * h ^ (2 * m) * D ^ (2 * m)

/-- Conditional covariance of the centred increment. The constant is universal.
`d` represents the conditional mean of the raw increment at the chosen step.
The input `ε` bounds the expected change of energy on the step. -/
def CovarianceBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type) [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
      (ν : ℝ → Measure (E × E)) (G a b d : E → ℝ) (K D h ε : ℝ),
      TwoTimeLaw μ ν → Measurable G → Measurable a → Measurable b →
      (∀ x, |G x| ≤ K ∧ 0 ≤ a x ∧ a x ≤ K ∧ |b x| ≤ D) →
      0 ≤ D → 0 < h → 0 ≤ ε → GeneratorPowers ν G a b 2 → Integrable d μ →
      (∀ t ∈ Set.Icc 0 h, (∫ z, |a z.2 - a z.1| ∂ν t) ≤ ε) →
      (∀ w : E → ℝ, Measurable w → (∀ x, |w x| ≤ 1) →
        (∫ z, w z.1 * (G z.2 - G z.1) ∂ν h) = ∫ x, w x * d x ∂μ) →
      (∀ᵐ x ∂μ, |d x| ≤ h * D) ∧
        ∀ w : E → ℝ, Measurable w → (∀ x, |w x| ≤ 1) →
          |(∫ z, w z.1 * (G z.2 - G z.1 - d z.1) ^ 2 ∂ν h) / h -
            2 * (∫ x, w x * a x ∂μ)| ≤
              2 * ε + C * D * Real.sqrt (h * K) + C * h * D ^ 2

def Stmt : Prop := MomentBound ∧ CovarianceBound

end SigmaModel.Bg.OneStep

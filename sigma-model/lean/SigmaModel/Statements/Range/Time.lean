module

public import SigmaModel.Statements.Range.Spectral

/-!
# u.range.harmonic-centred, u.range.time-anchor-decay and t.time/integral
P2:L6615–6631. The fixed-K integral of Theorem F at K=1 suffices.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

/-- P2:L6616. The uniform one-site marginal gives zero mean for
every positive-degree harmonic component, also on the plane. -/
def RelaxHarmonicCentred.Stmt : Prop :=
  ∀ (n l : ℕ), 3 ≤ n → 1 ≤ l → ∀ (a β : ℝ), 0 < a → 0 < β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ →
      ∀ I : Fin l → Fin n, (∫ q, harmonicL2 μ l (0 : Site R R) I q ∂μ) = 0

/-- P2:L6617–6624. The gap controls the squared heat norm at half-time;
hence the exponent is g, and the diagonal correlation is nonnegative
and antitone. Port the regularity proof from Paper 1. -/
def RelaxHarmonicDecay.Stmt : Prop :=
  ∀ (n l : ℕ), 3 ≤ n → 1 ≤ l → ∀ (a β : ℝ), 0 < a → 0 < β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → ∀ g : ℝ, 0 < g → ENNReal.ofReal g ≤ gap μ →
      let f := fun t => corrHarmonic μ l t (0 : Site R R) 0
      Continuous f ∧ (∀ t, 0 ≤ f t) ∧ Antitone f ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → f t ≤ f s * Real.exp (-(g * (t - s)))

/-- P2:L6621–6631, using the integral bound at T from Theorem F in place
of the earlier anchor. Antitonicity yields T f(T) ≤ the initial integral.
Integrate the exponential tail and retain the lower initial bound. -/
def RelaxTimeIntegral.Stmt : Prop :=
  ∀ (d T b c C : ℝ), 0 < d → 0 < T → 0 < b → 0 < c → 0 < C →
    ∀ f : ℝ → ℝ, Continuous f → (∀ t, 0 ≤ f t) → Antitone f →
    (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      f t ≤ f s * Real.exp (-(d / T * (t - s)))) →
    c * (T * b) ≤ (∫ t in (0 : ℝ)..T, f t) →
    (∫ t in (0 : ℝ)..T, f t) ≤ C * (T * b) →
    (∀ t : ℝ, T ≤ t → 0 ≤ f t ∧ f t ≤ C * Real.exp d * b *
      Real.exp (-(d * t / T))) ∧
    IntegrableOn f (Set.Ioi 0) ∧
    c * (T * b) ≤ (∫ t in Set.Ioi (0 : ℝ), f t) ∧
    (∫ t in Set.Ioi (0 : ℝ), f t) ≤ (C * (1 + d⁻¹)) * (T * b)

end SigmaModel

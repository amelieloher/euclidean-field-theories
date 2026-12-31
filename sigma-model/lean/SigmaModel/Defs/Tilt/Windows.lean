module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Statements.Entropy.Relative

/-!
# x.tilt.anchor, t.tilt.local (P2:L5196–5217, L5761–5767)
Graph balls are taken on the vertex torus. The divisor is the area of the
square even if some or all centres are excluded.
-/

@[expose] public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.Tilt

noncomputable section

def interiorCentres {R : ℕ} [NeZero R] (D : Finset (Site R R)) (u : ℕ) :
    Finset (Site R R) :=
  D.filter fun x => Compact.neighbourhood {x} u ⊆ D

def windowVariation {R : ℕ} [NeZero R] {V : Type*} [MeasurableSpace V]
    (μ ν : Measure (Site R R → V)) (D : Finset (Site R R)) (h u : ℕ) : ℝ≥0∞ :=
  (∑ x ∈ interiorCentres D u,
    Bg.tv (μ.map (Cal.restrictField (Compact.neighbourhood {x} u)))
      (ν.map (Cal.restrictField (Compact.neighbourhood {x} u)))) / (h : ℝ≥0∞)^2

/-- The uniform local law conclusion on the given array law at a single scale.
The entropy threshold is positive and is expressed before choosing the tilt. -/
def LocalAt {R : ℕ} [NeZero R] {V : Type*} [MeasurableSpace V]
    (ν : Measure (Site R R → V)) (u h₀ : ℕ) (ε δ : ℝ) : Prop :=
  ∀ (o : Site R R) (h : ℕ), h₀ ≤ h → 2*h ≤ R →
    ∀ (μ : Measure (Site R R → V)) [IsProbabilityMeasure μ],
      klDiv μ ν ≤ ENNReal.ofReal (ε * (h : ℝ)^2) →
      windowVariation μ ν (square o h) h u ≤ ENNReal.ofReal δ

end
end SigmaModel.Tilt



module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.Growth
public import KPZ.Statements.Transform

/-! # Stationary joint law under time and space translation -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- Shift the centred heights, anchored smoothed increments and noise together
(Theorem 11.1, Steps 1 and 4 of its proof).
For shifts `a,b`, observations at `(t,x)` become observations at `(t+a,x+b)`, with
anchoring at `F₁(H_a,b)`. The noise in these new coordinates is the pushforward by
the inverse shift. The increments represented this way include the recentering at the
new zero of the primitive in Step 4 of the proof of Theorem 11.1.

The law of the whole function of noise tests uses the product σ-field, so it includes
all finite coordinate laws and joint laws of measurable functions of countably many
tests. The height lists are finite and smoothing times are positive. The stationary law is
supplied explicitly. -/
def StationaryShift.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ),
    IsRegularWhiteNoise l ξ P → ∀ d v : ℝ, 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l → l < ⊤ →
  ∀ (μ : Measure Height), IsStationaryLaw η d v l μ →
  ∀ H : ℝ → Ω → Height, IsStationarySolution η d v ξ P H →
    (∀ t, P.map (fun ω => center l (H t ω)) = μ) →
  ∀ (a : ℝ) (b : Plane) (k m : ℕ) (t : Fin k → ℝ) (u bSmooth : Fin m → ℝ)
    (x : Fin m → Plane), (∀ j, 0 < bSmooth j) →
    P.map (fun ω =>
      ((fun i => (center l (H (t i + a) ω)).comp ⟨fun y => y + b, by fun_prop⟩),
        (fun j => smoothedHeight (bSmooth j) (H (u j + a) ω) (x j + b) -
          smoothedHeight 1 (H a ω) b),
        fun f : NoiseSpace l => mapNoise (l' := l) (spaceTimeShift l (-a) (fun _ => -b)) 1 ξ f ω)) =
    P.map (fun ω =>
      ((fun i => center l (H (t i) ω)),
        (fun j => smoothedHeight (bSmooth j) (H (u j) ω) (x j) -
          smoothedHeight 1 (H 0 ω) 0),
        fun f : NoiseSpace l => ξ f ω))

end KPZ.Foundations

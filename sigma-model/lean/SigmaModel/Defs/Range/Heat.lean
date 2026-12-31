module

public import SigmaModel.Statements.Main2
public import SigmaModel.Defs.Point.Range

/-!
# x.range.spectral-support, x.range.length, x.range.heat-orbit
P2:L6351–6354, L6485–6489, L6568–6571.

No choice of an inverse or of a gradient orbit is made by a definition.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace SigmaModel

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ}
variable {μ : Measure (Config ι n)}

/-- Spectral support in the closed interval [g,∞), P2:L6568–6569. -/
def RelaxSpectralSupport
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ) (g : ℝ) (f : FunL2 μ) : Prop :=
  P (fun r => if (r : ℝ) < g then 1 else 0) f = 0

/-- The scale in P2:L6487, used for β>0 and g+v>0. -/
noncomputable def relaxHeatLength (β g v : ℝ) : ℝ := max 1 (√(β / (g + v)))

/-- The orbit D exp(-tL) f at positive times, including strong continuity. -/
def IsRelaxHeatOrbit (f : FunL2 μ) (U : ℝ → FormL2 μ) : Prop :=
  ContinuousOn U (Set.Ioi 0) ∧
    ∀ t : ℝ, 0 < t → WithLp.toLp 2 (heat μ t f, U t) ∈ gradGraph μ

/-- Scalar formula for the gradient pairing (P2:L6353, L6473).
For v>0 the integral is absolutely convergent by heat contraction.
At v=0 it is the covariance. The formula permits uncentred inputs. -/
noncomputable def relaxScalarPairing [IsFiniteMeasure μ] (v : ℝ)
    (G F : FunL2 μ) : ℂ :=
  if 0 < v then
    ⟪G, F⟫_ℂ - (v : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
      (Real.exp (-v * t) : ℂ) * ⟪G, heat μ t F⟫_ℂ
  else ⟪G, F - Lp.const 2 μ (∫ q, F q ∂μ)⟫_ℂ

end SigmaModel

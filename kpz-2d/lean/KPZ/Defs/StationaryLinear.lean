module

public import KPZ.Defs.StationaryLaw
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The centred stationary heat convolution of the same white noise as the KPZ field. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- The linear heat operator on periodic fields, as a convolution on the plane
(Section 7.1). At elapsed time zero it is the identity. -/
def heatFlow (s : ℝ) (h : Plane → ℝ) (x : Plane) : ℝ :=
  if 0 < s then ∫ y, heatKernel s y * h (x - y) else h x

/-- The white-noise test of the centred stationary heat convolution at rate N
(Lemma 7.1, Step 2 of its proof, and Section 7.2), at unit strength. The cutoff η_d is
periodised; subtracting l⁻² removes the constant spatial mode. -/
def stationaryHeatProfile (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (N t : ℝ)
    (x : Plane) : ℝ × Plane → ℝ :=
  fun p => if p.1 < t then
    heatFlow (N * (t - p.1)) (periodize l (rescale d η)) (x - p.2) - (l.toReal ^ 2)⁻¹
  else 0

/-- The stationary mean-zero linear field at unit strength and rate N, evaluated by the
same white noise as H (Lemma 7.1, Step 2 of its proof, and the proof of Lemma 7.3). The profile
belongs to L² by exponential heat mixing on the fixed finite torus. The continuous version uses the
convention `toHeight`. Lemma 7.1 includes square integrability of the defining profiles and a.e.
pointwise agreement in the parameter range. -/
def stationaryHeatHeight {Ω : Type*} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d N : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (t : ℝ) (ω : Ω) : Height :=
  toHeight fun x =>
    let f := stationaryHeatProfile η d l N t x
    open Classical in
    if hf : MemLp f 2 (spaceTimeMeasure l) then ξ (hf.toLp f) ω else 0

/-- The centred quadratic Duhamel operator a ⋄ b of Step 2 of the proof of Lemma 7.1. The real
integral is over the absolute past up to t. The field H^(2) is obtained by taking both arguments
to be the same stationary linear field at rate one. -/
def centeredHeatDuhamel (l : ℝ≥0∞) (a b : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in Set.Iio t,
    let g := fun y => inner ℝ (gradient (a s) y) (gradient (b s) y)
    heatFlow (t-s) g x - cellMean l g

/-- Extended C^j norm using operator norms of iterated derivatives, equivalent to
the maximum of coordinate derivatives in Section 7.1. -/
def spatialCnNorm (j : ℕ) (h : Plane → ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin (j+1), ⨆ x, ‖iteratedFDeriv ℝ (i : ℕ) h x‖ₑ

end KPZ

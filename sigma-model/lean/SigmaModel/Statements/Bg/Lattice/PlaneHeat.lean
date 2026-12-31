module

public import SigmaModel.Defs.Dynamics
public import SigmaModel.Statements.Bg.Lattice.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# b.plane-heat

The diffusivity-one semigroup in L496–L504, its past cancellation at L8148–L8153,
its weighted profiles at L7892 and L8186, and its noise increments at L8266
use Gaussian convolution on `Amb 2`. The anchor has integral one (L487).
The first-moment hypothesis follows from the fixed support in L8148.

The semigroup law can be adapted from MarkovProcess,
`MarkovProcess/Examples/HeatSemigroupEuclidean.lean` in the `_work/MarkovProcess`
checkout, `MarkovProcess.heatMeasure_conv_heatMeasure` and
`MarkovProcess.heatMeasure_bind` (`LICENSE`, Apache 2.0). Its time parameter is the
variance, so use variance `2 * t` for the density here.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Bg

/-- The planar heat density, with the factors in the order of `SigmaModel.planeHeat`. -/
noncomputable def planeHeatKernel (t : ℝ) (x : Amb 2) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * t))

/-- The real-valued square norm, used for profiles asserted to be square integrable. -/
noncomputable def planeL2 (f : Amb 2 → ℝ) : ℝ :=
  Real.sqrt (∫ x, |f x| ^ 2)

/-- The time-addition and mass identities hold for integrable data. The plane heat
integrals at positive time and its output are integrable. The bound on the heat
density in two dimensions gives the universal smoothing constant. -/
def PlaneHeat.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : Amb 2 → ℝ), Integrable f →
      (∀ t : ℝ, 0 < t → ∀ x, Integrable (fun y => planeHeatKernel t (x - y) * f y)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (planeHeat t f) ∧
        (∫ x, planeHeat t f x) = (∫ x, f x) ∧
        (∫ x, |planeHeat t f x|) ≤ ∫ x, |f x|) ∧
      (∀ t v : ℝ, 0 ≤ t → 0 ≤ v → planeHeat t (planeHeat v f) = planeHeat (t + v) f) ∧
      (∀ t : ℝ, 0 < t →
        MemLp (planeHeat t f) 2 volume ∧
        planeL2 (planeHeat t f) ≤ C * (∫ x, |f x|) / Real.sqrt t) ∧
      (MemLp f 2 volume → ∀ t : ℝ, 0 ≤ t →
        MemLp (planeHeat t f) 2 volume ∧ planeL2 (planeHeat t f) ≤ planeL2 f)

/-- The universal bounds with a first moment, including square integrability in space-time.
The constant depends only on the time horizon. These hypotheses are available for
the fixed-support square-integrable tests at L8148–L8153 and the anchor at L487.
The anchored increment estimate is independent of the anchor. -/
def PlaneHeatPast.Stmt : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 < C ∧
    ∀ (f h : Amb 2 → ℝ), Integrable f → Integrable h → MemLp f 2 volume →
      MemLp h 2 volume → (∫ x, h x) = 1 →
    ∀ M : ℝ, 0 ≤ M →
      Integrable (fun x => ‖x‖ * (|f x| + |h x|)) →
      (∫ x, (1 + ‖x‖) * |f x|) + (∫ x, ‖x‖ * |h x|) * (∫ x, |f x|) ≤ M →
    ∀ t : ℝ, 0 ≤ t → t ≤ T →
      MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × Amb 2)) ∧
      (∀ v : ℝ, 1 ≤ v →
        let g := fun x => limitKernel h t f (-v, x)
        Integrable g ∧ MemLp g 2 volume ∧ (∫ x, g x) = 0 ∧
        Real.sqrt v * (∫ x, |g x|) + v * planeL2 g ≤ C * M) ∧
      ∀ d : ℝ, 0 ≤ d → t + d ≤ T →
        (∫ z : ℝ × Amb 2, |limitKernel h (t + d) f z - limitKernel h t f z| ^ 2) ≤
          2 * d * planeL2 f ^ 2

/-- The universal constant depends only on the fixed dimension, derivative order six
and weight exponent eight. Smooth compactly supported tests supply the weighted bounds
in L8171 and L8186, and Schwartz inputs also qualify. Time differentiation of
`planeHeat (t - u) f` gives the positive Laplacian of L7902 in the variable `u`. -/
def PlaneHeatDerivatives.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : Amb 2 → ℝ), ContDiff ℝ 6 f →
    ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      (∀ t : ℝ, 0 ≤ t → ContDiff ℝ 6 (planeHeat t f) ∧
        ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (planeHeat t f) x‖ ≤
          C * B * (1 + t) ^ 4) ∧
      ∀ (t : ℝ) (x : Amb 2), 0 ≤ t →
        HasDerivWithinAt (fun v => planeHeat v f x)
          (InnerProductSpace.laplacianWithin (planeHeat t f) Set.univ x) (Set.Ici 0) t

/-- Backward heat evolution on each open time interval separated by the stops
at `0` and `t`. L7902 defines the paper's positive Laplacian as the negative
of the Mathlib Laplacian. The data at L8171 and the fixed anchor supply the
weighted spatial derivative bounds used at L8186. -/
def PlaneHeatBackward.Stmt : Prop :=
  ∀ (f h : Amb 2 → ℝ), ContDiff ℝ 6 f → ContDiff ℝ 6 h →
    ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B ∧
        (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j h x‖ ≤ B) →
      ∀ (t u : ℝ), 0 ≤ t → u ≠ t → u ≠ 0 → ∀ x,
        HasDerivAt (fun v => limitKernel h t f (v, x))
          (-InnerProductSpace.laplacianWithin (fun y => limitKernel h t f (u, y)) Set.univ x) u

end SigmaModel.Bg

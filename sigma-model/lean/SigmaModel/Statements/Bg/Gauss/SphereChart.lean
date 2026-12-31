module

public import SigmaModel.Statements.Bg.Gauss.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# b.sphere-chart

u.s45.selector (L769–775) uses a one-site chart. x.s45.centre and p.exp.product use
the product chart about the parent spins for free and fixed physical coordinates
(L1313–1334, L1421–1425, L1507–1514). l.drift.finite and u.s67.mean-direction
use a common pole (L2214–2244, L2503–2511). x.s1011.chart uses the graph chart
(L3866–3881). u.s89.rough, e.loc.pin and x.s89.conditional use the one-site area,
pinned product charts and physical-coordinate integrals (L2789–2797, L3157–3179,
L3291–3302). On a positive-dimensional ambient space the area has finite nonzero
mass. If n = 0, centers exist only for the empty site family.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace SigmaModel.Bg

noncomputable section

/-- The tangent plane at a unit spin, with its induced inner product and Lebesgue measure. -/
abbrev SpinTangent {n : ℕ} (T : Sph n) : Submodule ℝ (Amb n) :=
  (ℝ ∙ (T : Amb n))ᗮ

/-- The graph parameterization on the open unit ball. -/
def spinGraphChart {n : ℕ} (T : Sph n) (z : SpinTangent T) : Amb n :=
  Real.sqrt (1 - ‖z‖ ^ 2) • (T : Amb n) + (z : Amb n)

/-- The exponential parameterization of the open hemisphere. -/
def spinExpChart {n : ℕ} (T : Sph n) (z : SpinTangent T) : Amb n :=
  Real.cos ‖z‖ • (T : Amb n) + Real.sinc ‖z‖ • (z : Amb n)

/-- Product change of measure for the graph chart on open hemispheres. The equality of
measures applies to measurable tests, including the spin integrands of L3866–3879.
Port balaban-lean (Apache-2.0, `LICENSE`):
`Balaban/LargeField/Base/SphereChart.lean:toSphere_restrict_hemisphere` and
`Balaban/LargeField/Base/HemispherePi.lean:lintegral_sphere_pi_hemisphere`.
The normalization divides each one-site measure by its total area. -/
def SphereGraphChart.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] (n : ℕ) (T : ι → Sph n),
    let σ := (volume : Measure (Amb n)).toSphere
    let H := Set.univ.pi
      (fun i => {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)})
    let ν := fun i =>
      ((volume : Measure (SpinTangent (T i))).restrict (Metric.ball 0 1)).withDensity
        (fun z => (σ Set.univ)⁻¹ * ENNReal.ofReal (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)
    ((Measure.pi fun _ : ι => sphUnif n).restrict H).map
        (fun q i => (q i : Amb n)) =
      (Measure.pi ν).map (fun z i => spinGraphChart (T i) (z i))

/-- The chart in the pinned formulas L1315, L1333 and L1421–1425, on the
positive hemisphere used by the small-chart cutoffs at L1507. On S⁰ the
tangent plane is zero and the sinc factor is one. The graph change of measure
reduces this to the radial change z ↦ sinc(‖z‖) z on the tangent ball. -/
def SphereExpChart.Stmt : Prop :=
  ∀ {ι : Type*} [Fintype ι] (n : ℕ) (T : ι → Sph n),
    let σ := (volume : Measure (Amb n)).toSphere
    let H := Set.univ.pi
      (fun i => {q : Sph n | 0 < inner ℝ (T i : Amb n) (q : Amb n)})
    let ν := fun i =>
      ((volume : Measure (SpinTangent (T i))).restrict (Metric.ball 0 (Real.pi / 2))).withDensity
        (fun z => (σ Set.univ)⁻¹ * ENNReal.ofReal (Real.sinc ‖z‖ ^ (n - 2)))
    ((Measure.pi fun _ : ι => sphUnif n).restrict H).map
        (fun q i => (q i : Amb n)) =
      (Measure.pi ν).map (fun z i => spinExpChart (T i) (z i))

end

end SigmaModel.Bg

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The plane, the torus of side `l`, paths and the heat kernel

Section 2 and Section 8.1.

The side `l` ranges over `ℝ≥0∞`. A finite `l` is the torus `𝕋_l = ℝ²/lℤ²`; `l = ∞` is the plane
(`𝕋_∞ = ℝ²`, Section 8.1). One definition serves both: for `l = ∞` we have
`l.toReal = 0`, so the lattice `l.toReal • ℤ²` is `{0}`, the periodisation keeps only the zero
translate and `|x|_∞ = |x|`. The statements assume `8 ≤ l` (or `1 ≤ l` where the paper says so);
`l = 0` would also give the plane and is never used.

A point of `𝕋_l` is represented by its lift to the plane; functions on `𝕋_l` are `l`-periodic
functions on the plane, and integrals over `𝕋_l` are integrals over the fundamental cell `cell l`.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace KPZ

/-- The plane `ℝ²`, with its Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A continuous path in the plane, indexed by all real times.

Section 8.2: "For a continuous path `X` in `ℝ²` let ...". A path defined on a time
interval `[s, t]` is extended by its end values (see `Path.clamp`). -/
abbrev Path := C(ℝ, Plane)

/-- The lattice of periods `lℤ²` of the torus `𝕋_l`, and `{0}` for `l = ∞`.

Section 8.1: "A superscript `l` periodises a planar kernel ... by summing over `lℤ²`
(only the zero translate for `l = ∞`)". For `l = ∞`, `l.toReal = 0`. -/
def lattice (l : ℝ≥0∞) : Set Plane :=
  Set.range fun m : Fin 2 → ℤ => l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))

/-- The distance to the lattice, `|x|_l = dist(x, lℤ²)`, and `|x|_∞ = |x|`.

Section 8.1: "We write `|x|_l = dist(x, lℤ²)` and `|x|_∞ = |x|`." -/
def torusNorm (l : ℝ≥0∞) (x : Plane) : ℝ := Metric.infDist x (lattice l)

/-- The periodisation `f^l(x) = ∑_{β ∈ lℤ²} f(x - β)` of a planar kernel; `f^∞ = f`.

Section 8.1: "A superscript `l` periodises a planar kernel `p, η_d, ρ_d` or `w` by
summing over `lℤ²` (only the zero translate for `l = ∞`)."
If the family is not summable, Lean's `tsum` is `0`; every kernel periodised in this
formalization is either compactly supported (finitely many nonzero terms) or Gaussian. -/
def periodize (l : ℝ≥0∞) (f : Plane → ℝ) (x : Plane) : ℝ := ∑' β : lattice l, f (x - β)

/-- The open fundamental cell `(-l/2, l/2)²` of `𝕋_l`, and the whole plane for `l = ∞`.

It differs from a half-open fundamental domain by a null set; it is used only as the domain of
integration that represents `𝕋_l` (Section 2: `𝕋_l = ℝ²/lℤ²`). -/
def cell (l : ℝ≥0∞) : Set Plane := {x | ∀ i, ENNReal.ofReal (2 * |x i|) < l}

/-- The heat kernel of `½Δ` on the plane, `p_t(x) = (2πt)⁻¹ exp(-|x|²/(2t))`.

Section 2: "Let `p_s` be the heat kernel of `½Δ`." Used for `t > 0` only. -/
def heatKernel (t : ℝ) (x : Plane) : ℝ := (2 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * t))

/-- The rescaled kernel `f_d(x) = d⁻² f(x/d)`.

Section 2: "We write `f_d(x) = d^{-2} f(x/d)`". Used for `d > 0` only. -/
def rescale (d : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ := (d ^ 2)⁻¹ * f (d⁻¹ • x)

/-- The path `X` stopped outside `[a, b]`: `u ↦ X(max a (min b u))`.

For `a ≤ b` it agrees with `X` on `[a, b]` and is constant before `a` and after `b`. It is used
to state the splitting of bridges (Section 8.2) for functionals that see only the
times in `[a, b]`. -/
def Path.clamp (a b : ℝ) (X : Path) : Path := ⟨fun u => X (max a (min b u)), by fun_prop⟩

end KPZ

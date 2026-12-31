module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Carriers for the background kernel statements

The square lattice is written in two coordinates. Strip widths are coordinatewise, using the
sup norm on complex coordinates. Kernel bounds keep row and column constants separate.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg

/-- The integer lattice for the bulk kernels and block digit sets. -/
abbrev Lattice := Fin 2 → ℤ

/-- Rectangular tori include either side of length one. -/
abbrev RectTorus (m₁ m₂ : ℕ) := ZMod m₁ × ZMod m₂

/-- The open strip of width `a` in each momentum coordinate. -/
def momentumStrip (a : ℝ) : Set (Fin 2 → ℂ) := {p | ∀ μ, |(p μ).im| < a}

/-- Periodicity under a `2π` shift of any one coordinate. -/
def MomentumPeriodic (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  ∀ μ p, f (Function.update p μ (p μ + (2 * Real.pi : ℝ))) = f p

/-- Bounded holomorphic periodic scalar symbols on a strip of width `a`. -/
def StripSymbol (a B : ℝ) (f : (Fin 2 → ℂ) → ℂ) : Prop :=
  MomentumPeriodic f ∧ DifferentiableOn ℂ f (momentumStrip a) ∧
    ∀ p ∈ momentumStrip a, ‖f p‖ ≤ B

/-- The unit square for normalized momentum integrals. -/
def unitMomentumCube : Set (Fin 2 → ℝ) := Set.Icc (fun _ => -1 / 2) (fun _ => 1 / 2)

/-- The positive phase used in the inverse discrete transform and in lattice plane waves. -/
noncomputable def latticeWave (p : Fin 2 → ℂ) (x : Lattice) : ℂ :=
  Complex.exp (Complex.I * ∑ μ, p μ * (x μ : ℂ))

/-- A normalized plane coefficient. The rescaling uses unit Lebesgue volume on the cube. -/
noncomputable def planeCoeff (f : (Fin 2 → ℝ) → ℂ) (x : Lattice) : ℂ :=
  ∫ u in unitMomentumCube, f (fun μ => 2 * Real.pi * u μ) *
    latticeWave (fun μ => -((2 * Real.pi * u μ : ℝ) : ℂ)) x

/-- Centered rectangular momenta, interpreted in `[-π, π]` in each coordinate. -/
noncomputable def torusMomentum {m₁ m₂ : ℕ} (k : RectTorus m₁ m₂) : Fin 2 → ℝ :=
  ![2 * Real.pi * (k.1.valMinAbs : ℝ) / m₁, 2 * Real.pi * (k.2.valMinAbs : ℝ) / m₂]

/-- A counting quadratic form with coercivity constant `γ`. -/
def IsKernelCoercive {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (γ : ℝ) : Prop :=
  ∀ v : ι → ℂ, γ * (∑ x, ‖v x‖ ^ 2) ≤ (∑ x, star (v x) * (A *ᵥ v) x).re

/-- Row and column bounds with weights `exp (a * d x y)`, including absolute summability.
Costs may be distances between different grids or diameters between finite footprints. -/
def KernelBound {ι κ R : Type*} [Norm R] (d : ι → κ → ℝ) (a : ℝ)
    (K : ι → κ → R) (r c : ℝ) : Prop :=
  (∀ x, Summable (fun y => Real.exp (a * d x y) * ‖K x y‖) ∧
    (∑' y, Real.exp (a * d x y) * ‖K x y‖) ≤ r) ∧
  (∀ y, Summable (fun x => Real.exp (a * d x y) * ‖K x y‖) ∧
    (∑' x, Real.exp (a * d x y) * ‖K x y‖) ≤ c)

end SigmaModel.Bg

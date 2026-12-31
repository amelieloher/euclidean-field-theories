module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Order.Partition.Finpartition
public import SigmaModel.Defs.Spins
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure

/-!
# b.wick, b.cumulants, b.gaussian-homotopy, b.gauss-inverse, b.wedge-algebra

Shared labelled partitions and coordinate arrays. See L1930–1932, L3345–3356,
L3902–3912, L4330–4343 and L6549–6555.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix ContDiff

namespace SigmaModel.Bg

noncomputable section

/-- A partition joins the groups when no proper nonempty union of groups is closed under it.
Labels distinguish repeated occurrences of the same coordinate. -/
def ConnectsGroups {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {s : Finset ι} (group : ι → κ) (π : Finpartition s) : Prop :=
  ∀ g : Finset κ,
    (∀ b ∈ π.parts, (∀ i ∈ b, group i ∈ g) ∨ (∀ i ∈ b, group i ∉ g)) →
    g = ∅ ∨ g = univ

/-- The joint cumulant for a nonempty family with integrable subproducts. -/
def jointCumulant {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] (μ : Measure Ω) (X : ι → Ω → 𝕜) : 𝕜 :=
  ∑ π : Finpartition (univ : Finset ι),
    (-1 : 𝕜) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : 𝕜) *
      ∏ b ∈ π.parts, (∫ x, ∏ i ∈ b, X i x ∂μ)

/-- Partial derivative with respect to one ordinary Gaussian coordinate. -/
def coordDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  fderiv ℝ f z (Pi.single i 1)

/-- The common scalar-angle Gaussian interpolation, with centered noise. -/
def gaussianAngle {ι : Type*} (m z ζ : ι → ℝ) (θ : ℝ) : ι → ℝ :=
  fun i => m i + Real.cos θ * (z i - m i) + Real.sin θ * ζ i

/-- The scalar-to-vector angle integral. The Gaussian noise is centered. -/
def gaussianG0 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (m : ι → ℝ) (f : (ι → ℝ) → ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  ∫ θ in Set.Ioc 0 (Real.pi / 2),
    ∫ ζ, ζ i * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P

/-- Two-vector coefficients in the ordered basis, with the half-sum convention in pairings. -/
abbrev TwoCoeffs (ι A : Type*) := ι → ι → A

/-- Coefficient array of the wedge in the given order. -/
def wedgeCoeffs {ι A : Type*} [Ring A] (X Y : ι → A) : TwoCoeffs ι A :=
  fun i j => X i * Y j - X j * Y i

/-- Coordinate divergence of a vector with score `s`. -/
def coordDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ i, (s z i * F z i - coordDeriv i (fun x => F x i) z)

/-- The same divergence on the first index of a two-vector. -/
def coordDivTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → TwoCoeffs ι ℝ) (z : ι → ℝ) (j : ι) : ℝ :=
  coordDiv s (fun x i => F x i j) z

/-- The Gaussian score in the ordinary coordinates. -/
def gaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (P : Matrix ι ι ℝ) (z : ι → ℝ) : ι → ℝ :=
  P⁻¹ *ᵥ (z - m)

/-- Bounded by a polynomial in the coordinate sup norm, through every fixed derivative order. -/
def HasPolynomialJets {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∀ r : ℕ, ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
      ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ C * (1 + ‖z‖) ^ k

end

end SigmaModel.Bg

module

public import SigmaModel.Statements.Bg.Sphere.ShortestRotation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# b.rotation-group

b.form-core uses smoothing that commutes with the unweighted derivatives in the
smooth-core passages at L224–238, L4710 and L4753. The group is Mathlib's
special orthogonal matrix group. L3280 also uses Haar integration on rotations.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise

namespace SigmaModel.Bg

/-- Compactness of the rotation group used for the Haar probability and the
smooth core. Each entry is bounded by one and the defining matrix equations
are closed. This includes the trivial groups in dimensions zero and one. -/
def RotationGroupCompact.Stmt : Prop :=
  ∀ n : ℕ, CompactSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ)

/-- Haar probability and smooth normalized cutoffs with arbitrarily small support
in the ambient matrix norm. Left and right invariance are both available for
change of variables in the averaging operator. Mathlib provides `Measure.haarMeasure`.
Compactness follows from entry bounds and the defining closed matrix equations.
The radius has no restriction beyond positivity. -/
def RotationGroup.Stmt : Prop :=
  ∀ n : ℕ,
    let G := Matrix.specialOrthogonalGroup (Fin n) ℝ
    letI : MeasurableSpace G := borel G
    ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ ρ : Matrix (Fin n) (Fin n) ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
          (∀ g : G, 0 ≤ ρ g.1) ∧
          (∀ g : G, ε ≤ ‖g.1 - 1‖ → ρ g.1 = 0) ∧
          Integrable (fun g : G => ρ g.1) μ ∧ (∫ g : G, ρ g.1 ∂μ) = 1

/-- Smooth local section of the action. The open hemisphere about (e) supplies
the nonantipodal premise; the section actually extends to the whole
nonantipodal region. The formula is that of `ShortestRotation.Stmt`. -/
def RotationGroupSection.Stmt : Prop :=
  ∀ (n : ℕ) (e : Sph n),
    ∃ S : Amb n → Matrix (Fin n) (Fin n) ℝ,
      ContDiffOn ℝ ∞ S {v | -1 < inner ℝ (e : Amb n) v} ∧
      S e = 1 ∧ ∀ v : Sph n, -1 < inner ℝ (e : Amb n) (v : Amb n) →
        S v ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        (Matrix.toEuclideanLin (𝕜 := ℝ) (S v)) e = (v : Amb n)

end SigmaModel.Bg

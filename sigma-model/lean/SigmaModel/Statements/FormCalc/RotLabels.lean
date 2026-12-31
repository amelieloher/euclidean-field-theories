module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SigmaModel.Defs.FormCalc.RotLabels

/-!
# x.s1011.labels, e.pin.projections, x.s1011.tensors

The facts which show that the definitions of `Defs/FormCalc/RotLabels.lean` are the objects of the
paper (L3838–L3844, L4297–L4305, L3902–L3904). The wedge identities for rotation labels are in
`Bg/Gauss2/WedgeAlgebra.lean`, and `Bg.wedgeCoeffs` is the common convention.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix

namespace SigmaModel.FormCalc

open Classical in
/-- The unit arrays are a basis of the skew arrays, orthonormal for `|A|² = tr(A*A)/2`; the
rotations move a unit vector by total squared length `d = n - 1` (L4761), and `|Av| ≤ |A||v|`. -/
def LabelBasis.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (n : ℕ),
    (∀ A : X → Matrix (Fin n) (Fin n) ℝ, (∀ x, (A x).transpose = -A x) →
      (∀ x, A x = ∑ α : RotLabel X n, labelCoeff A α • unitRot α x) ∧
      ∑ x, soNormSq (A x) = ∑ α : RotLabel X n, labelCoeff A α ^ 2) ∧
    (∀ α η : RotLabel X n, labelCoeff (unitRot α) η = if α = η then 1 else 0) ∧
    (∀ q : Sph n, ∑ p ∈ planes n,
      ‖Matrix.toEuclideanLin (planeGen p.1 p.2) (q : Amb n)‖ ^ 2 = (n : ℝ) - 1) ∧
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n), A.transpose = -A →
      ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ soNormSq A * ‖v‖ ^ 2

/-- (e.pin.projections) and the sentence after it: at a unit vector `e` the two parts are orthogonal
projections on the skew matrices, the horizontal part has norm `|Ae|`, the vertical part fixes `e`
and equals `Π_e A Π_e`. -/
def PinProjections.Stmt : Prop :=
  ∀ (n : ℕ) (e : Sph n) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec (e : Amb n) (e : Amb n)
    (horizontalPart e A).transpose = -horizontalPart e A ∧
    (verticalPart e A).transpose = -verticalPart e A ∧
    Matrix.toEuclideanLin (horizontalPart e A) (e : Amb n) =
      Matrix.toEuclideanLin A (e : Amb n) ∧
    Matrix.toEuclideanLin (verticalPart e A) (e : Amb n) = 0 ∧
    verticalPart e A = P * A * P ∧
    soNormSq (horizontalPart e A) = ‖Matrix.toEuclideanLin A (e : Amb n)‖ ^ 2 ∧
    soNormSq A = soNormSq (horizontalPart e A) + soNormSq (verticalPart e A) ∧
    horizontalPart e (horizontalPart e A) = horizontalPart e A ∧
    horizontalPart e (verticalPart e A) = 0

/-- The algebra of `δ_D` and `E` at L3902–L3904 and L3937–L3948, in every degree: `δ_D² = 0`, `E² =
0`, `δ_D E = -E δ_D`, `δ_{D+W} = δ_D + E`. In degrees at most two this is `Bg.WedgeContraction`. -/
def TensorAlgebra.Stmt : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (D W : (κ → ℝ) → ℝ), ContDiff ℝ 2 D → ContDiff ℝ 2 W →
    (∀ (j : ℕ) (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ), ContDiff ℝ 1 F → (∀ z, IsAltArray (F z)) →
      ∀ z, IsAltArray (tensorDiv D F z) ∧ IsAltArray (tensorContract W F z) ∧
        ∀ I, tensorDiv (fun y => D y + W y) F z I = tensorDiv D F z I + tensorContract W F z I) ∧
    ∀ (j : ℕ) (F : (κ → ℝ) → (Fin (j + 1 + 1) → κ) → ℝ), ContDiff ℝ 2 F →
      (∀ z, IsAltArray (F z)) → ∀ z I,
        tensorDiv D (tensorDiv D F) z I = 0 ∧ tensorContract W (tensorContract W F) z I = 0 ∧
        tensorDiv D (tensorContract W F) z I = -tensorContract W (tensorDiv D F) z I

/-- With weight `e^{-D} dz / j!` in degree `j`, `δ_D` is the transpose of the exterior derivative,
and the divergence commutes with the push-forward under a map `Ψ` on all indices (L3903–L3904). The
tensor has compact support in an open set `O` on which `D` and `Ψ` are smooth, and the test is any
smooth form on the target. With `Ψ = id` this is the first assertion. Users: l.lift.inverse, L4489.
-/
def TensorPushForward.Stmt : Prop :=
  ∀ (κ E : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ)
    (O : Set (κ → ℝ)) (D : (κ → ℝ) → ℝ) (Ψ : (κ → ℝ) → E)
    (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ) (φ : E → E [⋀^Fin j]→L[ℝ] ℝ), IsOpen O →
    ContDiffOn ℝ 1 D O → ContDiffOn ℝ 2 Ψ O → ContDiffOn ℝ 1 F O → (∀ z, IsAltArray (F z)) →
    HasCompactSupport F → tsupport F ⊆ O → ContDiff ℝ 1 φ →
    (j.factorial : ℝ)⁻¹ * ∫ z, (∑ I, tensorDiv D F z I *
        φ (Ψ z) fun k => fderiv ℝ Ψ z (Pi.single (I k) 1)) * Real.exp (-D z) =
      ((j + 1).factorial : ℝ)⁻¹ * ∫ z, (∑ J, F z J *
        extDeriv φ (Ψ z) fun k => fderiv ℝ Ψ z (Pi.single (J k) 1)) * Real.exp (-D z)

end SigmaModel.FormCalc

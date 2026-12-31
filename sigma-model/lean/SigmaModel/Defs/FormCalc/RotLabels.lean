module

public import SigmaModel.Defs.Forms
public import SigmaModel.Defs.FormCalc.Products
public import SigmaModel.Statements.Bg.Lp.MixedNorm

/-!
# x.s1011.labels, e.pin.projections, x.s1011.tensors

(Paper, L3838–L3844, L3902–L3904, L4297–L4303, L4326–L4332.)

* A rotation label is a site and a coordinate plane. `unitRot α` is the unit array `E_α` and
  `labelCoeff A α` the coefficient `A_α` of an array of skew matrices, so `A = ∑_α A_α E_α`. The
  rotation field `R(A)_x = A_x q_x` is `rotArr (fun _ => 1) A` as a one-form
  (`Defs/FormCalc/Box.lean`).
* `[F]_p` and `‖F‖_{p,2}` are `Bg.MixedNorm.maxNorm` and `Bg.MixedNorm.squareNorm` over the labels.
  An alternating array counts ordered pairs with half weight: `pairNorm`.
* `rotWedge X C` is `X^{∧2} C = ½ ∑_{α,η} C_{αη} X(E_α) ∧ X(E_η)`.
* `horizontalPart e A` and `verticalPart e A` are `𝗁_e A` and `𝗏_e A`.
* `tensorDiv D F` is `(δ_D F)_I = ∑_a (-∂_a + ∂_a D) F_{aI}` in coordinates, in every positive
  degree, and `tensorContract W F` the contraction `E` of the first index with `∂W`. On scalars both
  are zero by convention, so no definition is needed there.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.FormCalc

/-- A rotation label: a site and a coordinate plane. -/
abbrev RotLabel (X : Type*) (n : ℕ) : Type _ := X × {p : Fin n × Fin n // p.1 < p.2}

variable {X : Type*} {n : ℕ}

open Classical in
/-- The unit array `E_α`. -/
noncomputable def unitRot (α : RotLabel X n) (x : X) : Matrix (Fin n) (Fin n) ℝ :=
  if x = α.1 then planeGen α.2.1.1 α.2.1.2 else 0

/-- The coefficient of `E_α` in an array of skew matrices. -/
def labelCoeff (A : X → Matrix (Fin n) (Fin n) ℝ) (α : RotLabel X n) : ℝ := A α.1 α.2.1.1 α.2.1.2

/-- `‖C‖_{p,2}` for an array on ordered pairs of labels, with half weight. -/
noncomputable def pairNorm {Ω Λ E : Type*} [MeasurableSpace Ω] [Fintype Λ] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ) (C : Λ → Λ → Ω → E) : ℝ :=
  Bg.MixedNorm.squareNorm μ p (fun a : Λ × Λ => C a.1 a.2) / √2

/-- `X^{∧2} C`, for a map `X` from labels to one-forms given by its values on the unit arrays. -/
noncomputable def rotWedge {Λ ι : Type*} [Fintype Λ] (Y : Λ → ι × Fin n → ℝ) (C : Λ → Λ → ℝ) :
    Idx ι n 2 → ℝ :=
  fun I => (∑ α, ∑ η, C α η * wedgeArr (Y α) (Y η) I) / 2

/-- `𝗁_e A = (Ae) e* - e (Ae)*`. -/
noncomputable def horizontalPart (e : Amb n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (A *ᵥ e) e - Matrix.vecMulVec e (A *ᵥ e)

/-- `𝗏_e A = A - 𝗁_e A`. -/
noncomputable def verticalPart (e : Amb n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A - horizontalPart e A

section Tensors

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {j : ℕ}

/-- The divergence with weight `e^{-D}` of a contravariant tensor of degree `j + 1`. -/
noncomputable def tensorDiv (D : (κ → ℝ) → ℝ) (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ) (z : κ → ℝ)
    (I : Fin j → κ) : ℝ :=
  ∑ a, (-Bg.coordDeriv a (fun y => F y (Fin.cons a I)) z +
    Bg.coordDeriv a D z * F z (Fin.cons a I))

/-- Contraction of the first index with `∂W`. -/
noncomputable def tensorContract (W : (κ → ℝ) → ℝ) (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ) (z : κ → ℝ)
    (I : Fin j → κ) : ℝ :=
  ∑ a, Bg.coordDeriv a W z * F z (Fin.cons a I)

/-- The exterior derivative of an alternating array of degree `j`. -/
noncomputable def coordExt (φ : (κ → ℝ) → (Fin j → κ) → ℝ) (z : κ → ℝ) (J : Fin (j + 1) → κ) : ℝ :=
  ∑ k : Fin (j + 1), (-1) ^ (k : ℕ) *
    Bg.coordDeriv (J k) (fun y => φ y fun l => J (k.succAbove l)) z

/-- An array is alternating. -/
def IsAltArray (F : (Fin j → κ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin j)) (I : Fin j → κ), F (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) * F I

end Tensors

end SigmaModel.FormCalc

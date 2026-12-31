module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.L2Space
public import SigmaModel.Defs.Spins

/-!
# One-forms, two-forms and the cost of a rotation (paper, L228–L241, L369–L379)

A finite set `ι` of sites, a law `ν` on `Config ι n` (a conditional law `condLaw β Q η`, or a torus law).

* A smooth one-form is given by a smooth ambient coefficient field `a`; it is the pullback to the product
  of spheres of `∑_x a_x · dq_x`. Its value is the tangential part, and its exterior derivative is the
  ambient one restricted to tangent vectors, because `d` commutes with pullback. No curvature term
  and no chart occurs.
* The adjoint `δ` of `d` (L229) is defined weakly: `W = δV` iff `⟨a, W⟩ = ⟨da, V⟩` for every smooth
  one-form `a`. This is the adjoint of the closure of `d` from smooth forms.
* `rotCost ν w A` is `𝒦_{Q,h}[A,A]` of (e.cost) with `w = β/h²`; `h = ∞` is `w = 0`. The set in the
  infimum contains the value of `V = 0` and is bounded below by zero.
* `hodgePairing ν s U` is `⟨U, (I + sℋ)⁻¹ U⟩` for the operator `ℋ = Dδ + δd` of (e.hodge), written as the
  supremum of `2⟨U,α⟩ - ‖α‖² - s(‖δα‖² + ‖dα‖²)` over its form domain `Dom δ ∩ Dom d` (L237).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The projection `Π_e v = v - (e·v) e` (L213). -/
noncomputable def tang (e v : Amb n) : Amb n := v - inner ℝ e v • e

/-- The coordinate vector `e_i` of `ℝ^n`. -/
noncomputable def basisVec (i : Fin n) : Amb n := EuclideanSpace.single i (1 : ℝ)

/-- The ambient coordinates of a configuration. -/
def ambient {ι : Type*} (q : Config ι n) : ι → Amb n := fun x => (q x : Amb n)

/-- A smooth one-form `∑_x a_x · dq_x`, by a smooth ambient coefficient field. -/
structure SmoothForm (ι : Type*) [Fintype ι] (n : ℕ) where
  /-- the coefficient field -/
  toFun : (ι → Amb n) → ι → Amb n
  /-- smoothness -/
  smooth : ContDiff ℝ ∞ toFun

open Classical in
/-- Value of a smooth one-form: the tangential part of its coefficients. -/
noncomputable def SmoothForm.val (a : SmoothForm ι n) (q : Config ι n) (x : ι) : Amb n :=
  tang (q x) (a.toFun (ambient q) x)

open Classical in
/-- Exterior derivative of a smooth one-form in the tangent directions `Π e_i` at `x` and `Π e_j` at `y`. -/
noncomputable def SmoothForm.ext (a : SmoothForm ι n) (q : Config ι n) (x y : ι) (i j : Fin n) : ℝ :=
  inner ℝ (fderiv ℝ a.toFun (ambient q) (Pi.single x (tang (q x) (basisVec i))) y)
      (tang (q y) (basisVec j)) -
    inner ℝ (fderiv ℝ a.toFun (ambient q) (Pi.single y (tang (q y) (basisVec j))) x)
      (tang (q x) (basisVec i))

/-- Square integrable tangential one-forms. -/
def IsOneForm (ν : Measure (Config ι n)) (W : Config ι n → ι → Amb n) : Prop :=
  (∀ x, MemLp (fun q => W q x) 2 ν) ∧ ∀ q x, inner ℝ (q x : Amb n) (W q x) = 0

/-- Square integrable two-forms, as matrices in both site and vector indices: antisymmetric and
tangential in each index. -/
def IsTwoForm (ν : Measure (Config ι n)) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) : Prop :=
  (∀ x y i j, MemLp (fun q => V q x y i j) 2 ν) ∧
    (∀ q x y i j, V q y x j i = -V q x y i j) ∧
    ∀ q x y j, ∑ i, (q x : Amb n) i * V q x y i j = 0

/-- `‖W‖²` for a one-form. -/
noncomputable def oneFormSq (ν : Measure (Config ι n)) (W : Config ι n → ι → Amb n) : ℝ :=
  ∫ q, ∑ x, ‖W q x‖ ^ 2 ∂ν

/-- `‖V‖²` for a two-form: half the sum over ordered indices (L230). -/
noncomputable def twoFormSq (ν : Measure (Config ι n)) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) : ℝ :=
  ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, V q x y i j ^ 2) / 2 ∂ν

/-- `W = δV`, the adjoint of `d` in the law `ν` (L229), for a two-form `V` and a one-form `W`. -/
def IsCodiff (ν : Measure (Config ι n)) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ)
    (W : Config ι n → ι → Amb n) : Prop :=
  IsTwoForm ν V ∧ IsOneForm ν W ∧ ∀ a : SmoothForm ι n, ∫ q, ∑ x, inner ℝ (a.val q x) (W q x) ∂ν =
    ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V q x y i j) / 2 ∂ν

/-- The rotation field `U_A = (A q_x)_x` (L371). -/
noncomputable def rotField (A : Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) (x : ι) : Amb n :=
  Matrix.toEuclideanLin A (q x : Amb n)

/-- The cost of a rotation per site, `𝒦_{Q,h}[A,A]` of (e.cost), with penalty weight `w = β/h²`. -/
noncomputable def rotCost (ν : Measure (Config ι n)) (w : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {c | ∃ V W, IsCodiff ν V W ∧
    c = (oneFormSq ν (fun q x => rotField A q x - W q x) + w * twoFormSq ν V) / Fintype.card ι}

/-- The generator of rotation in the coordinate plane `(i,j)`; `|A|² = tr(A*A)/2 = 1`. -/
def planeGen (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1 - Matrix.single j i 1

/-- `|A|² = tr(A*A)/2` (L370). -/
noncomputable def soNormSq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := (A.transpose * A).trace / 2

/-- Pairs `i < j` of coordinates: the orthonormal basis of coordinate planes (L378). -/
def planes (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- `tr 𝒦_{Q,h}`. -/
noncomputable def traceCost (ν : Measure (Config ι n)) (w : ℝ) : ℝ :=
  ∑ p ∈ planes n, rotCost ν w (planeGen p.1 p.2)

/-- A smooth real function of all spins and its spherical gradient. -/
structure SmoothFun (ι : Type*) [Fintype ι] (n : ℕ) where
  /-- the extension to the ambient space -/
  toFun : (ι → Amb n) → ℝ
  /-- smoothness -/
  smooth : ContDiff ℝ ∞ toFun

open Classical in
/-- The spherical gradient of a smooth real function. -/
noncomputable def SmoothFun.grad (g : SmoothFun ι n) (q : Config ι n) (x : ι) : Amb n :=
  tang (q x) (WithLp.toLp 2 fun i => fderiv ℝ g.toFun (ambient q) (Pi.single x (basisVec i)))

/-- `f = δα` for a one-form `α`: the adjoint of the gradient. -/
def IsDivergence (ν : Measure (Config ι n)) (α : Config ι n → ι → Amb n) (f : Config ι n → ℝ) : Prop :=
  IsOneForm ν α ∧ MemLp f 2 ν ∧ ∀ g : SmoothFun ι n,
    ∫ q, f q * g.toFun (ambient q) ∂ν = ∫ q, ∑ x, inner ℝ (α q x) (g.grad q x) ∂ν

/-- `b = dα` for the closure of `d` from smooth one-forms (L230), for a one-form `α` and a two-form `b`. -/
def IsExterior (ν : Measure (Config ι n)) (α : Config ι n → ι → Amb n)
    (b : Config ι n → ι → ι → Fin n → Fin n → ℝ) : Prop :=
  IsOneForm ν α ∧ IsTwoForm ν b ∧ ∀ ε > 0, ∃ a : SmoothForm ι n, oneFormSq ν (fun q x => α q x - a.val q x) +
    twoFormSq ν (fun q x y i j => b q x y i j - a.ext q x y i j) < ε

/-- `⟨U, (I + sℋ)⁻¹ U⟩` for the operator `ℋ` of (e.hodge), as a supremum over its form domain. The set
contains zero and is bounded above by `‖U‖²`. -/
noncomputable def hodgePairing (ν : Measure (Config ι n)) (s : ℝ) (U : Config ι n → ι → Amb n) : ℝ :=
  sSup {c | ∃ α b f, IsExterior ν α b ∧ IsDivergence ν α f ∧
    c = 2 * ∫ q, ∑ x, inner ℝ (U q x) (α q x) ∂ν - oneFormSq ν α -
      s * (∫ q, f q ^ 2 ∂ν + twoFormSq ν b)}

/-- The direction of the mean spin of a finite set of sites, zero if the mean vanishes (L398, L5156). -/
noncomputable def meanDir {κ : Type*} (η : Config κ n) (S : Finset κ) : Amb n :=
  ‖∑ x ∈ S, (η x : Amb n)‖⁻¹ • ∑ x ∈ S, (η x : Amb n)

end SigmaModel

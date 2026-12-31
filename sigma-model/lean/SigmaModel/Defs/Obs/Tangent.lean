module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SigmaModel.Defs.Forms
public import SigmaModel.Statements.Bg.Gauss.SphereChart

/-!
# Tangent Gaussian fields and covariance windows (paper, L1107-L1115, L1156-L1161)

`ι` is the finite free set `E`, `T` the unit vectors, `D` a real matrix with columns `ι`, `C` the
scalar covariance. All errors are explicit kernels: `E_N` is scalar, `R_N` has values in the ambient
space, and `E_T` has values in the linear maps of the ambient space. No square root and no
orthonormal frame occurs.

The windows are defined on any set of sites `V` with a distance `d`, for a finite subset `E`, so
that locality in `E` can be stated.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] {n : ℕ}

/-- `𝓔 = ⨁ T_x^⊥` with Lebesgue measure (L1108). -/
abbrev TangentFields (T : ι → Sph n) : Type := (x : ι) → Bg.SpinTangent (T x)

/-- The projection `Π_e`, as a linear map. -/
noncomputable def tangL (e : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ e).smulRight e

/-- `E_N = N - 𝖧` with `N = J*𝖧J` (L1112, L1133): the entry is `-½ 𝖧_{xy} |T_x - T_y|²`. -/
noncomputable def radialError (C : Matrix ι ι ℝ) (T : ι → Sph n) : Matrix ι ι ℝ :=
  fun x y => -(C⁻¹ x y) / 2 * ‖(T x : Amb n) - T y‖ ^ 2

/-- `R_N = Π𝖧J` (L1112): the entry is `𝖧_{xy} Π_{T_x} T_y`. -/
noncomputable def mixedError (C : Matrix ι ι ℝ) (T : ι → Sph n) (x y : ι) : Amb n :=
  C⁻¹ x y • tang (T x : Amb n) (T y : Amb n)

/-- `E_T = Π(𝖧 - A)Π - R_N N⁻¹ R_N*` with `A = D*D` (L1112, L1134). It is `G⁻¹ - ΠAΠ` on the tangent
fields (`TangentGaussian`). -/
noncomputable def tangentError (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : ι → Sph n) (x y : ι) :
    Amb n →L[ℝ] Amb n :=
  (C⁻¹ - Dᵀ * D) x y • (tangL (T x : Amb n) ∘L tangL (T y : Amb n)) -
    ∑ w, ∑ w', (C⁻¹ + radialError C T)⁻¹ w w' •
      (innerSL ℝ (mixedError C T y w')).smulRight (mixedError C T x w)

/-- The quadratic form of a kernel of linear maps. -/
noncomputable def fieldForm (E : ι → ι → Amb n →L[ℝ] Amb n) (z : ι → Amb n) : ℝ :=
  ∑ x, ∑ y, inner ℝ (z x) (E x y (z y))

/-- `Dz + F`. -/
noncomputable def affineField (D : Matrix ρ ι ℝ) (F : ρ → Amb n) (z : ι → Amb n) (r : ρ) : Amb n :=
  ∑ x, D r x • z x + F r

/-- `μ = -GΠD*F` with `G = Π𝖢Π` (L1114). -/
noncomputable def tangentMean (D : Matrix ρ ι ℝ) (C : Matrix ι ι ℝ) (T : ι → Sph n) (F : ρ → Amb n)
    (x : ι) : Amb n :=
  -tang (T x : Amb n) (∑ y, C x y • tang (T y : Amb n) (∑ r, D r y • F r))

/-- `z = μ + gΠZ` for a sample `Z`, given by its coordinates (L1114). -/
noncomputable def tangentSample (T : ι → Sph n) (μ : ι → Amb n) (g : ℝ)
    (Z : ι × Fin n → ℝ) (x : ι) :
    Amb n :=
  μ x + g • tang (T x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))

/-! ### Windows -/

section Window

variable {V : Type} [DecidableEq V]

open Classical in
/-- The window `Ω_x = {y ∈ E : d(y,x) ≤ r}` (L1157). -/
noncomputable def window (d : V → V → ℝ) (E : Finset V) (r : ℝ) (x : V) : Finset V :=
    E.filter fun y => d y x ≤ r

open Classical in
/-- `𝖯_v(y,x) = 1{y ∈ Ω_x} ((A_{Ω_x} + v)⁻¹)_{yx}` (L1159) for `x ∈ E`, zero otherwise. -/
noncomputable def windowInv (A : V → V → ℝ) (d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (y x : V) : ℝ :=
  if h : y ∈ window d E r x ∧ x ∈ window d E r x then
    ((Matrix.of fun a b : window d E r x => A a b + if a = b then v else 0)⁻¹ ⟨y, h.1⟩ ⟨x, h.2⟩)
        else 0

/-- `𝖢_v = (𝖯_v + 𝖯_v*)/2` (L1159). -/
noncomputable def windowCov (A : V → V → ℝ) (d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (y x : V) : ℝ :=
  (windowInv A d E r v y x + windowInv A d E r v x y) / 2

/-- `𝖴_v = (A + v)𝖢_v - I` on `E` (L1159), zero otherwise. -/
noncomputable def windowDefect (A : V → V → ℝ) (d : V → V → ℝ) (E : Finset V) (r v : ℝ)
    (y x : V) : ℝ :=
  if y ∈ E ∧ x ∈ E then
    ∑ z ∈ E, (A y z + if y = z then v else 0) * windowCov A d E r v z x - if y = x then 1
        else 0 else 0

/-- `-(log A_{Ω_x})_{xx}` as the resolvent integral used in the proof (L1190-L1194). -/
noncomputable def windowLog (A : V → V → ℝ) (d : V → V → ℝ) (E : Finset V) (r : ℝ) (x : V) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), (windowInv A d E r v x x - (1 + v)⁻¹)

/-- `(𝖠 𝖡^j)_{xx}` on `E`: closed walks from `x` with first factor `𝖠` and then `j` factors `𝖡`. -/
noncomputable def walkDiag (E : Finset V) (A B : V → V → ℝ) (j : ℕ) (x : V) : ℝ :=
  if h : x ∈ E then ((Matrix.of fun a b : E => A a b) * (Matrix.of fun a b : E => B a b) ^ j)
      ⟨x, h⟩ ⟨x, h⟩
  else 0

/-- A distance on sites with quadratic growth of balls, uniformly over tori and the plane. -/
structure IsSiteDist (d : V → V → ℝ) (K : ℝ) : Prop where
  /-- zero on the diagonal -/
  self : ∀ x, d x x = 0
  /-- nonnegative -/
  nonneg : ∀ x y, 0 ≤ d x y
  /-- symmetric -/
  symm : ∀ x y, d x y = d y x
  /-- triangle inequality -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  /-- quadratic growth -/
  growth : ∀ (x : V) (s : ℝ) (S : Finset V), 0 ≤ s → (∀ y ∈ S, d y x ≤ s) → (S.card : ℝ) ≤
      K * (1 + s) ^ 2

end Window

end SigmaModel

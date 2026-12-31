module

public import SigmaModel.Statements.Obs.Gaussian
public import SigmaModel.Proofs.Bg.Gauss.Algebra.GaussianAlgebra
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartGeometry
public import Mathlib.Analysis.Matrix.Order

/-! # Coordinates for `TangentGaussian` and `TangentIntegral` (L1107–L1142)

Use an orthonormal basis of each tangent plane, with the unit spin as the
radial column. Ambient coordinates are indexed by the site and component.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker

namespace SigmaModel.GaussianCoordinates

noncomputable section

variable {ι : Type} {n : ℕ}

abbrev AmbientIndex (ι : Type) (n : ℕ) := ι × Fin n
abbrev TangentIndex (ι : Type) (n : ℕ) := ι × Fin (n - 1)

def flatten (v : ι → Amb n) : AmbientIndex ι n → ℝ := fun p => (v p.1).ofLp p.2

def unflatten (v : AmbientIndex ι n → ℝ) (x : ι) : Amb n :=
  WithLp.toLp 2 fun i => v (x, i)

@[simp] theorem flatten_unflatten (v : AmbientIndex ι n → ℝ) : flatten (unflatten v) = v := rfl

@[simp] theorem unflatten_flatten (v : ι → Amb n) : unflatten (flatten v) = v := rfl

theorem tang_apply (e v : Amb n) : tangL e v = tang e v := rfl

theorem tang_mem (e : Sph n) (v : Amb n) : tang (e : Amb n) v ∈ Bg.SpinTangent e := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [tang, inner_sub_right, inner_smul_right, norm_eq_of_mem_sphere]

theorem spin_inner_tangent (e : Sph n) (v : Bg.SpinTangent e) :
    inner ℝ (e : Amb n) (v : Amb n) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem tang_eq_self (e : Sph n) (v : Bg.SpinTangent e) :
    tang (e : Amb n) (v : Amb n) = v := by
  simp [tang, spin_inner_tangent]

theorem inner_tang (e : Sph n) (v : Bg.SpinTangent e) (w : Amb n) :
    inner ℝ (v : Amb n) (tang (e : Amb n) w) = inner ℝ (v : Amb n) w := by
  have hv : inner ℝ (v : Amb n) (e : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  simp [tang, inner_sub_right, inner_smul_right, hv]

def tangentBasis (e : Sph n) : OrthonormalBasis (Fin (n - 1)) ℝ (Bg.SpinTangent e) :=
  (stdOrthonormalBasis ℝ (Bg.SpinTangent e)).reindex
    (finCongr (by have h := Bg.HarmonicsZonal.tangent_finrank e; omega))

def tangentCoords (T : ι → Sph n) (z : TangentFields T) : TangentIndex ι n → ℝ :=
  fun p => ((tangentBasis (T p.1)).repr (z p.1)).ofLp p.2

def tangentFields (T : ι → Sph n) (u : TangentIndex ι n → ℝ) : TangentFields T :=
  fun x => (tangentBasis (T x)).repr.symm (unflatten u x)

@[simp] theorem tangentCoords_fields (T : ι → Sph n) (u : TangentIndex ι n → ℝ) :
    tangentCoords T (tangentFields T u) = u := by
  funext p
  simp [tangentCoords, tangentFields, unflatten]

@[simp] theorem tangentFields_coords (T : ι → Sph n) (z : TangentFields T) :
    tangentFields T (tangentCoords T z) = z := by
  funext x
  exact (tangentBasis (T x)).repr.symm_apply_apply (z x)

theorem tangentFields_sum (T : ι → Sph n) (u : TangentIndex ι n → ℝ) (x : ι) :
    (tangentFields T u x : Amb n) = ∑ i, u (x, i) • (tangentBasis (T x) i : Amb n) := by
  have hr := (tangentBasis (T x)).sum_repr (tangentFields T u x)
  have h := congrArg (fun z : Bg.SpinTangent (T x) => (z : Amb n)) hr
  simpa only [Submodule.coe_sum, Submodule.coe_smul, tangentFields,
    LinearIsometryEquiv.apply_symm_apply, unflatten, WithLp.ofLp_toLp] using h.symm

variable [Fintype ι] [DecidableEq ι]

def tangentRows (T : ι → Sph n) : Matrix (TangentIndex ι n) (AmbientIndex ι n) ℝ :=
  fun p q => if p.1 = q.1 then (tangentBasis (T p.1) p.2 : Amb n).ofLp q.2 else 0

def radialCols (T : ι → Sph n) : Matrix (AmbientIndex ι n) ι ℝ :=
  fun p x => if p.1 = x then (T p.1 : Amb n).ofLp p.2 else 0

theorem tangentRows_mulVec (T : ι → Sph n) (Z : AmbientIndex ι n → ℝ) (p : TangentIndex ι n) :
    (tangentRows T *ᵥ Z) p = inner ℝ (tangentBasis (T p.1) p.2 : Amb n) (unflatten Z p.1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tangentRows, unflatten, mul_comm]

theorem tangentRows_project (T : ι → Sph n) (Z : AmbientIndex ι n → ℝ) :
    tangentFields T (tangentRows T *ᵥ Z) =
      fun x => ⟨tang (T x : Amb n) (unflatten Z x), tang_mem (T x) _⟩ := by
  rw [← tangentFields_coords T (fun x => ⟨_, tang_mem (T x) _⟩)]
  congr 1
  funext p
  rw [tangentRows_mulVec]
  change _ = ((tangentBasis (T p.1)).repr ⟨_, tang_mem (T p.1) _⟩).ofLp p.2
  rw [OrthonormalBasis.repr_apply_apply]
  exact (inner_tang (T p.1) _ _).symm

theorem tangentRows_transpose_mulVec (T : ι → Sph n) (u : TangentIndex ι n → ℝ) :
    (tangentRows T)ᵀ *ᵥ u = flatten (fun x => (tangentFields T u x : Amb n)) := by
  funext p
  simp [flatten, tangentFields_sum, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    tangentRows, WithLp.ofLp_sum, WithLp.ofLp_smul, mul_comm]

theorem radialCols_mulVec (T : ι → Sph n) (u : ι → ℝ) :
    radialCols T *ᵥ u = flatten (fun x => u x • (T x : Amb n)) := by
  funext p
  simp [radialCols, flatten, Matrix.mulVec, dotProduct, mul_comm]

theorem radialCols_transpose_mulVec (T : ι → Sph n) (Z : AmbientIndex ι n → ℝ) (x : ι) :
    ((radialCols T)ᵀ *ᵥ Z) x = inner ℝ (T x : Amb n) (unflatten Z x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, radialCols, unflatten, eq_comm, mul_comm]

theorem orthogonalFrame (T : ι → Sph n) : Bg.IsGaussianFrame (tangentRows T) (radialCols T) := by
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, tangentRows_transpose_mulVec, Matrix.one_mulVec]
    funext p
    rw [tangentRows_mulVec, unflatten_flatten]
    have h := congrFun (tangentCoords_fields T (Pi.single j 1)) p
    simpa only [tangentCoords, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner] using h
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, radialCols_mulVec, Matrix.one_mulVec]
    funext x
    rw [radialCols_transpose_mulVec, unflatten_flatten, inner_smul_right]
    simp [norm_eq_of_mem_sphere]
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, radialCols_mulVec, Matrix.zero_mulVec]
    funext p
    rw [tangentRows_mulVec, unflatten_flatten, inner_smul_right,
      real_inner_comm, spin_inner_tangent, mul_zero]
    rfl
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      tangentRows_transpose_mulVec, radialCols_mulVec, Matrix.one_mulVec]
    rw [tangentRows_project]
    have h : ((radialCols T)ᵀ *ᵥ Pi.single j (1 : ℝ)) =
        fun x => inner ℝ (T x : Amb n) (unflatten (Pi.single j (1 : ℝ)) x) :=
      funext (radialCols_transpose_mulVec T _)
    rw [h]
    funext p
    let v := unflatten (Pi.single j (1 : ℝ)) p.1
    change (tang (T p.1 : Amb n) v).ofLp p.2 +
      (inner ℝ (T p.1 : Amb n) v • (T p.1 : Amb n)).ofLp p.2 = v.ofLp p.2
    exact congrArg (fun w : Amb n => w.ofLp p.2) (sub_add_cancel _ _)

section Componentwise

variable {κ : Type} [Fintype κ]

def componentwise (n : ℕ) (A : Matrix κ ι ℝ) : Matrix (AmbientIndex κ n) (AmbientIndex ι n) ℝ :=
  A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

omit [DecidableEq ι] [Fintype κ] in
theorem componentwise_action (A : Matrix κ ι ℝ) (v : ι → Amb n) (x : κ) :
    unflatten (componentwise n A *ᵥ flatten v) x = ∑ y, A x y • v y := by
  apply WithLp.ofLp_injective
  funext i
  simp [unflatten, flatten, componentwise, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, WithLp.ofLp_sum]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem componentwise_transpose (A : Matrix κ ι ℝ) :
    (componentwise n A)ᵀ = componentwise n Aᵀ := by
  rw [componentwise, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, componentwise]

omit [Fintype ι] [DecidableEq ι] in
theorem componentwise_gram (D : Matrix κ ι ℝ) :
    (componentwise n D)ᵀ * componentwise n D = componentwise n (Dᵀ * D) := by
  rw [componentwise_transpose]
  simp only [componentwise, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq ι] in
theorem componentwise_posDef {A : Matrix ι ι ℝ} (h : A.PosDef) :
    (componentwise n A).PosDef := h.kronecker Matrix.PosDef.one

theorem componentwise_inv (C : Matrix ι ι ℝ) :
    (componentwise n C)⁻¹ = componentwise n C⁻¹ := by
  rw [componentwise, Matrix.inv_kronecker, inv_one, componentwise]

omit [DecidableEq ι] in
theorem dotProduct_flatten (v w : ι → Amb n) :
    flatten v ⬝ᵥ flatten w = ∑ x, inner ℝ (v x) (w x) := by
  simp [flatten, dotProduct, Fintype.sum_prod_type, EuclideanSpace.inner_eq_star_dotProduct,
    mul_comm]

theorem tangent_dotProduct (T : ι → Sph n) (v w : TangentIndex ι n → ℝ) :
    v ⬝ᵥ w = ∑ x, inner ℝ (tangentFields T v x : Amb n) (tangentFields T w x : Amb n) := by
  have h := (orthogonalFrame T).row
  calc
    _ = (tangentRows T)ᵀ *ᵥ v ⬝ᵥ ((tangentRows T)ᵀ *ᵥ w) := by
      rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec,
        dotProduct_comm]
    _ = _ := by rw [tangentRows_transpose_mulVec, tangentRows_transpose_mulVec,
      dotProduct_flatten]

theorem project_action (T : ι → Sph n) (A : Matrix ι ι ℝ) (u : TangentIndex ι n → ℝ)
    (x : ι) :
    (tangentFields T ((tangentRows T * componentwise n A * (tangentRows T)ᵀ) *ᵥ u) x :
      Amb n) = tang (T x : Amb n) (∑ y, A x y • (tangentFields T u y : Amb n)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tangentRows_project]
  simp only [tangentRows_transpose_mulVec]
  exact congrArg (tang (T x : Amb n)) (componentwise_action A _ x)

end Componentwise

end

end SigmaModel.GaussianCoordinates

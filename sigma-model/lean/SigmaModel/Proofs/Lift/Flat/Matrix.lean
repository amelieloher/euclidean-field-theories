module

public import SigmaModel.Defs.Lift.Chart
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import Mathlib.Tactic.Ring

/-!
# Matrix coefficients for LiftFlatLinear (L3883–L3890)

Write the precision and drift in the common frame as inner products of
transported tangent axes. The unit precision on the normals cancels exactly.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatLinear

open Bg

noncomputable section

variable {X Y : Type} [Fintype X] {n : ℕ}

private abbrev Coord (X : Type) (n : ℕ) := LiftChart.Coord X n

private def axis (i : Fin n) : Amb n := EuclideanSpace.single i 1

private def spinBlock (A : X → Fin n → Amb n) : Matrix (Coord X n) (Coord X n) ℝ :=
  open Classical in
  fun i j => if i.1 = j.1 then A j.1 j.2 i.2 else 0

private theorem block_mul_right (M : Matrix (Coord X n) (Coord X n) ℝ)
    (A : X → Fin n → Amb n) (i j : Coord X n) :
    (M * spinBlock A) i j = ∑ t : Fin n, M i (j.1, t) * A j.1 j.2 t := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, spinBlock, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem block_mul_left (A : X → Fin n → Amb n)
    (M : Matrix (Coord X n) (Coord X n) ℝ) (i j : Coord X n) :
    ((spinBlock A)ᵀ * M) i j = ∑ t : Fin n, A i.1 i.2 t * M (i.1, t) j := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, spinBlock,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem inner_coords (a b : Amb n) : inner ℝ a b = ∑ i : Fin n, a i * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, star_trivial, mul_comm]

private theorem block_gram (A B : X → Fin n → Amb n) (i j : Coord X n) :
    ((spinBlock A)ᵀ * spinBlock B) i j =
      open Classical in
      if i.1 = j.1 then inner ℝ (A i.1 i.2) (B j.1 j.2) else 0 := by
  classical
  rw [block_mul_left, inner_coords]
  by_cases h : i.1 = j.1 <;> simp [spinBlock, h]

private theorem tensor_sandwich (A B : X → Fin n → Amb n) (M : Matrix X X ℝ)
    (i j : Coord X n) :
    ((spinBlock A)ᵀ * Matrix.of (spinCovCoords n (fun x y => M x y)) * spinBlock B) i j =
      M i.1 j.1 * inner ℝ (A i.1 i.2) (B j.1 j.2) := by
  classical
  rw [Matrix.mul_assoc, block_mul_left, inner_coords, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [block_mul_right]
  change A i.1 i.2 t * (∑ s : Fin n, (if t = s then M i.1 j.1 else 0) * B j.1 j.2 s) = _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem tensor_mulVec (M : Matrix X X ℝ) (a : X → Amb n) (i : Coord X n) :
    (Matrix.of (spinCovCoords n (fun x y => M x y)) *ᵥ (fun u => a u.1 u.2)) i =
      ∑ y : X, M i.1 y * a y i.2 := by
  classical
  change (∑ j : X × Fin n, (if i.2 = j.2 then M i.1 j.1 else 0) * a j.1 j.2) = _
  simp only [Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem tensor_inner (A : X → Fin n → Amb n) (M : Matrix X X ℝ) (a : X → Amb n)
    (i : Coord X n) :
    (((spinBlock A)ᵀ * Matrix.of (spinCovCoords n (fun x y => M x y))) *ᵥ (fun u => a u.1 u.2)) i =
      ∑ y : X, M i.1 y * inner ℝ (A i.1 i.2) (a y) := by
  classical
  rw [← Matrix.mulVec_mulVec]
  have hb (v : Coord X n → ℝ) :
      ((spinBlock A)ᵀ *ᵥ v) i = ∑ t : Fin n, A i.1 i.2 t * v (i.1, t) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
      spinBlock, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hb]
  simp only [tensor_mulVec]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [inner_coords, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype X] in
private theorem tangent_block (D : LiftChart X Y n) (V : Config Y n) :
    D.tangent V = spinBlock (fun x i => spinProj (V (D.parent x)) (axis i)) := by
  classical
  ext i j
  by_cases h : i.1 = j.1 <;> simp [LiftChart.tangent, spinBlock, axis, h]

private theorem axis_basis {a : Amb n} : (∑ i : Fin n, a i • axis i) = a := by
  ext j
  simp [axis, Pi.single_apply]

private def projMap (a : Amb n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ a).smulRight a

private theorem projMap_apply (a u : Amb n) : projMap a u = spinProj a u := rfl

omit [Fintype X] in
private theorem tangent_symmetric (D : LiftChart X Y n) (V : Config Y n) :
    (D.tangent V)ᵀ = D.tangent V := by
  classical
  ext i j
  rw [tangent_block]
  by_cases h : i.1 = j.1
  · simp [Matrix.transpose_apply, spinBlock, h, spinProj, axis,
      EuclideanSpace.inner_single_right, eq_comm,
      mul_comm]
  · simp [Matrix.transpose_apply, spinBlock, h, Ne.symm h]

private theorem rotate_inner (e v : Sph n) (h : -1 < inner ℝ (e : Amb n) (v : Amb n))
    (u t : Amb n) :
    inner ℝ (shortestRotation e v u) (shortestRotation e v t) = inner ℝ u t := by
  let R := shortestRotation (e : Amb n) v
  let I : Amb n →ₗᵢ[ℝ] Amb n := ⟨R.toLinearMap, (ShortestRotation.proof n e v h).1⟩
  exact I.inner_map_map u t

private theorem rotate_proj (e v : Sph n) (h : -1 < inner ℝ (e : Amb n) (v : Amb n))
    (u : Amb n) :
    spinProj v (shortestRotation e v u) = shortestRotation e v (spinProj e u) := by
  have he := (ShortestRotation.proof n e v h).2.1
  rw [spinProj, spinProj, map_sub, map_smul]
  have hi := rotate_inner e v h (e : Amb n) u
  rw [he] at hi ⊢
  rw [hi]

omit [Fintype X] in
private theorem commonFrame_block (D : LiftChart X Y n) (e : Sph n) (V : Config Y n) :
    D.commonFrame e V =
      spinBlock (fun x i => shortestRotation e (V (D.parent x)) (axis i)) := by
  classical
  ext i j
  by_cases h : i.1 = j.1 <;> simp [LiftChart.commonFrame, spinBlock, axis, spinMatrix, h]

private theorem tangent_frame (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n)) :
    D.tangent V * D.commonFrame e V =
      spinBlock (fun x i => shortestRotation e (V (D.parent x)) (spinProj e (axis i))) := by
  classical
  ext i j
  rw [commonFrame_block, block_mul_right, tangent_block]
  let v := V (D.parent j.1)
  let q := shortestRotation e v (axis j.2)
  have he := congrArg (fun t : Amb n => projMap v t i.2) (axis_basis (a := q))
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, projMap_apply] at he
  by_cases hij : i.1 = j.1
  · simp only [spinBlock, hij, ite_true]
    change (∑ t, spinProj v (axis t) i.2 * q t) =
      shortestRotation e v (spinProj e (axis j.2)) i.2
    rw [← rotate_proj e v (h j.1)]
    simpa only [mul_comm] using he
  · simp [spinBlock, hij]

open Classical in
private theorem frame_orthogonal (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n)) :
    (D.commonFrame e V)ᵀ * D.commonFrame e V = 1 := by
  classical
  ext i j
  rw [commonFrame_block, block_gram, Matrix.one_apply]
  by_cases hij : i.1 = j.1
  · simp [hij, rotate_inner _ _ (h j.1), axis, EuclideanSpace.inner_single_right,
      Prod.ext_iff, eq_comm]
  · simp [hij, Prod.ext_iff]

private theorem normal_frame (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n)) :
    (D.tangent V * D.commonFrame e V)ᵀ * D.commonFrame e V = D.tangent (fun _ => e) := by
  classical
  ext i j
  rw [tangent_frame D e V h, commonFrame_block, block_gram, tangent_block]
  by_cases hij : i.1 = j.1
  · simp only [spinBlock, hij, ite_true]
    rw [rotate_inner e (V (D.parent j.1)) (h j.1)]
    simp [axis, EuclideanSpace.inner_single_right, spinProj, eq_comm, mul_comm]
  · simp [spinBlock, hij]

theorem precision_entry [Fintype Y] (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n))
    (M : Matrix X X ℝ) (i j : LiftChart.Coord X n) :
    ((D.commonFrame e V)ᵀ * D.precision V * D.commonFrame e V - D.flatPrecision e M) i j =
      let t := spinProj (e : Amb n) (EuclideanSpace.single i.2 1)
      let t' := spinProj (e : Amb n) (EuclideanSpace.single j.2 1)
      let A := D.avgᵀ * D.avg
      (D.kinetic + A) i.1 j.1 *
        (inner ℝ (shortestRotation e (V (D.parent i.1)) t)
          (shortestRotation e (V (D.parent j.1)) t') - inner ℝ t t') +
        (D.kinetic i.1 j.1 - M i.1 j.1) * inner ℝ t t' := by
  classical
  let P := D.tangent V
  let R := D.commonFrame e V
  let T := D.tangent (fun _ => e)
  let A := D.avgᵀ * D.avg
  let S := Matrix.of (spinCovCoords n (fun x y => (D.kinetic + A) x y))
  let E := Matrix.of (spinCovCoords n (fun x y => (M + A) x y))
  have hP : Pᵀ = P := tangent_symmetric D V
  have hT : Tᵀ = T := tangent_symmetric D _
  have hn : (P * R)ᵀ * R = T := normal_frame D e V h
  have hn' : Rᵀ * P * R = T := by simpa only [Matrix.transpose_mul, hP] using hn
  have ho : Rᵀ * R = 1 := frame_orthogonal D e V h
  have he : Rᵀ * (P * S * P + (1 - P)) * R = (P * R)ᵀ * S * (P * R) + (1 - T) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.transpose_mul, hP, ho, hn']
    simp only [Matrix.mul_assoc]
  change (Rᵀ * (P * S * P + (1 - P)) * R - (T * E * T + (1 - T))) i j = _
  rw [he]
  simp only [Matrix.sub_apply, Matrix.add_apply, add_sub_add_right_eq_sub]
  have hR : P * R = _ := tangent_frame D e V h
  have hblock : T = spinBlock (fun _ t => spinProj e (axis t)) := tangent_block D _
  have hflat : T * E * T = (spinBlock (fun _ t => spinProj e (axis t)))ᵀ * E *
      spinBlock (fun _ t => spinProj e (axis t)) := by
    calc
      _ = Tᵀ * E * T := by rw [hT]
      _ = _ := by rw [hblock]
  rw [hR, hflat]
  dsimp only [S, E]
  rw [tensor_sandwich, tensor_sandwich]
  simp only [Matrix.add_apply, axis]
  ring

theorem drift_entry (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n))
    (M : Matrix X X ℝ) (w : LiftChart.Coord Y n → ℝ) (i : LiftChart.Coord X n) :
    ((D.commonFrame e V)ᵀ *ᵥ D.drift V - D.flatDrift e M w) i =
      let t := spinProj (e : Amb n) (EuclideanSpace.single i.2 1)
      let R := shortestRotation e (V (D.parent i.1))
      (spinNoise D.strength)⁻¹ * ∑ y : X, D.kinetic i.1 y *
        inner ℝ (R t) (V (D.parent y) : Amb n) -
        ∑ y : X, M i.1 y * inner ℝ t (WithLp.toLp 2 (fun j => w (D.parent y, j))) := by
  let P := D.tangent V
  let R := D.commonFrame e V
  let T := D.tangent (fun _ => e)
  have hP : Pᵀ = P := tangent_symmetric D V
  have hT : Tᵀ = T := tangent_symmetric D _
  have hRP : Rᵀ * P = (P * R)ᵀ := by rw [Matrix.transpose_mul, hP]
  simp only [Pi.sub_apply, LiftChart.drift, LiftChart.flatDrift, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  have hR : P * R = _ := tangent_frame D e V h
  have hblock : Tᵀ = (spinBlock (fun _ t => spinProj e (axis t)))ᵀ :=
    congrArg Matrix.transpose (tangent_block D (fun _ => e))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRP, hR, Matrix.mulVec_mulVec]
  have h₁ := tensor_inner
    (fun x j => shortestRotation e (V (D.parent x)) (spinProj e (axis j)))
    D.kinetic (fun y => (V (D.parent y) : Amb n)) i
  have h₂ := tensor_inner (fun _ j => spinProj e (axis j))
    M (fun y => WithLp.toLp 2 (fun j => w (D.parent y, j))) i
  have he : T = (spinBlock (fun _ t => spinProj e (axis t)))ᵀ := hT.symm.trans hblock
  simp only [← he] at h₂
  exact congrArg₂ (fun a b : ℝ => (spinNoise D.strength)⁻¹ * a - b) h₁ h₂

end

end SigmaModel.LiftFlatLinear

module

public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Smooth
public import SigmaModel.Proofs.Bg.Forms.CostSmooth.Basis

/-! The bilinear rotation source and its basis-independent trace (L378, L5869). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.CostSmooth

open FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ}

@[expose] noncomputable def wedgeMatrix : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mk₂ ℝ (fun v z i j => v i * z j - z i * v j)
    (by
      intro v w z
      ext i j
      change (v + w) i * z j - z i * (v + w) j =
        (v i * z j - z i * v j) + (w i * z j - z i * w j)
      simp only [PiLp.add_apply]
      ring)
    (by
      intro c v z
      ext i j
      change (c • v) i * z j - z i * (c • v) j = c * (v i * z j - z i * v j)
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring)
    (by
      intro v z w
      ext i j
      change v i * (z + w) j - (z + w) i * v j =
        (v i * z j - z i * v j) + (v i * w j - w i * v j)
      simp only [PiLp.add_apply]
      ring)
    (by
      intro c v z
      ext i j
      change v i * (c • z) j - (c • z) i * v j = c * (v i * z j - z i * v j)
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring)

theorem wedgeMatrix_entry (v z : Amb n) (i j : Fin n) :
    wedgeMatrix v z i j = v i * z j - z i * v j := rfl

theorem wedgeMatrix_skew (v z : Amb n) : (wedgeMatrix v z).transpose = -wedgeMatrix v z := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, wedgeMatrix_entry]
  ring

theorem wedgeMatrix_swap (v z : Amb n) : wedgeMatrix z v = -wedgeMatrix v z := by
  ext i j
  simp [wedgeMatrix_entry]

@[simp] theorem wedgeMatrix_self (v : Amb n) : wedgeMatrix v v = 0 := by
  ext i j
  simp [wedgeMatrix_entry]

theorem wedgeMatrix_basis (i j : Fin n) : wedgeMatrix (basisVec i) (basisVec j) = planeGen i j := by
  ext a b
  simp only [wedgeMatrix_entry, planeGen, Matrix.sub_apply, Matrix.single_apply, basisVec,
    PiLp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  congr 1 <;> congr 1 <;> apply propext <;> aesop

theorem wedgeMatrix_apply (v z u : Amb n) :
    Matrix.toEuclideanLin (wedgeMatrix v z) u = inner ℝ z u • v - inner ℝ v u • z := by
  ext i
  change (∑ j, wedgeMatrix v z i j * u j) = _
  simp only [wedgeMatrix_entry, sub_mul, Finset.sum_sub_distrib, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  congr 1 <;> rw [Finset.sum_mul] <;> apply Finset.sum_congr rfl <;>
    intro j _ <;> ring

omit [Fintype ι] in
theorem wedgeField_rotate (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v z : Amb n)
    (q : Config ι n) (x : ι) :
    rotField (wedgeMatrix (g v) (g z)) (rotConfig g q) x =
      g (rotField (wedgeMatrix v z) q x) := by
  simp only [rotField, wedgeMatrix_apply, rotConfig, rotSpin, Subtype.coe_mk,
    LinearIsometryEquiv.inner_map_map, map_sub, map_smul]

private noncomputable def rotationArray (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Config ι n) : Arr ℝ ι n 1 :=
  arr (oneArr fun x i => rotField A q x i)

private theorem rotationArray_mem (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (A : Matrix (Fin n) (Fin n) ℝ) : MemLp (rotationArray A) 2 ν := by
  have h : Continuous (rotationArray (ι := ι) A) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro I
    have hc : Continuous (fun q : Config ι n => rotField A q (I 0).1) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A).continuous.comp
        (continuous_subtype_val.comp (continuous_apply (I 0).1))
    exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (I 0).2).continuous.comp hc)
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem rotationArray_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    rotationArray (ι := ι) (A + B) = rotationArray A + rotationArray B := by
  funext q
  ext I
  simp [rotationArray, arr, oneArr, rotField, map_add]

private theorem rotationArray_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    rotationArray (ι := ι) (c • A) = c • rotationArray A := by
  funext q
  ext I
  simp [rotationArray, arr, oneArr, rotField, map_smul]

private theorem oneCls_rotation (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    oneCls ℝ ν (rotField A) =
      (formSpace ℝ ν 1).orthogonalProjectionOnto ((rotationArray_mem ν A).toLp _) := by
  classical
  unfold oneCls cls
  change (if h : MemLp (rotationArray A) 2 ν then
    (formSpace ℝ ν 1).orthogonalProjectionOnto (h.toLp _) else 0) = _
  rw [dite_eq_left (rotationArray_mem ν A)]

/-- Rotation sources depend linearly on the generating matrix. -/
@[expose] noncomputable def rotationSource (ν : Measure (Config ι n)) [IsFiniteMeasure ν] :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] FormSp ℝ ν 1 where
  toFun A := oneCls ℝ ν (rotField A)
  map_add' A B := by
    simp only [oneCls_rotation, ← map_add]
    apply congrArg ((formSpace ℝ ν 1).orthogonalProjectionOnto)
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun (rotationArray_add A B)))
  map_smul' c A := by
    simp only [oneCls_rotation, RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]
    apply congrArg ((formSpace ℝ ν 1).orthogonalProjectionOnto)
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun (rotationArray_smul c A)))

/-- The minimum graph pair is linear in the rotation matrix. -/
@[expose] noncomputable def rotationMinimum (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (pen : ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] WithLp 2 (FormSp ℝ ν 1 × FormSp ℝ ν 2) where
  toFun A := minPair (extGraph ℝ ν (fun _ => (Real.sqrt pen)⁻¹) 1) (rotationSource ν A)
  map_add' A B := by
    simp only [map_add, minPair]
    rw [← map_add (extGraph ℝ ν (fun _ => (Real.sqrt pen)⁻¹) 1).starProjection]
    congr 1
    rw [← WithLp.toLp_add]
    simp
  map_smul' c A := by
    simp only [map_smul, minPair, RingHom.id_apply]
    rw [← map_smul (extGraph ℝ ν (fun _ => (Real.sqrt pen)⁻¹) 1).starProjection]
    congr 1
    rw [← WithLp.toLp_smul]
    simp

theorem rotationMinimum_apply (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (pen : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    rotationMinimum ν pen A = minPair (extGraph ℝ ν (fun _ => (Real.sqrt pen)⁻¹) 1)
      (oneCls ℝ ν (rotField A)) := rfl

end SigmaModel.Bg.CostSmooth

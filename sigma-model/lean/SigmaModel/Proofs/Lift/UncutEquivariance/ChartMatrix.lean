module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartProjection
public import SigmaModel.Proofs.Spin.Output.Graph

/-! Rotation of the parent chart and polynomial covariance for L4014. -/

public section

open scoped Matrix RealInnerProductSpace
open Matrix
namespace SigmaModel.LiftUncut

open SpinOutput

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (r : Amb n ≃ₗᵢ[ℝ] Amb n)
variable (V : Config Y n) (z : LiftChart.Coord X n → ℝ)

theorem rotation_orthogonal [DecidableEq X] :
    let R : Matrix (X × Fin n) (X × Fin n) ℝ := gaussianRotation r
    Rᵀ * R = 1 ∧ R * Rᵀ = 1 := by
  intro R
  have hI : spinCovCoords n (1 : Matrix X X ℝ) = 1 := by
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases hi : i = j <;> simp [spinCovCoords, Matrix.one_apply, Prod.mk.injEq, hi]
  have h := gaussianRotation_precision r (1 : Matrix X X ℝ)
  rw [hI, Matrix.mul_one] at h
  exact ⟨h, mul_eq_one_comm.mp h⟩

theorem matrix_eq_of_mulVec {I : Type*} {J : Type*} [Fintype J] [DecidableEq J]
    {M N : Matrix I J ℝ} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have hh := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using hh

omit [Fintype Y] in
theorem tangent_mulVec (x : X) (i : Fin n) :
    (D.tangent V *ᵥ z) (x, i) = Bg.spinProj (V (D.parent x))
      (WithLp.toLp 2 fun j => z (x, j)) i := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [LiftChart.tangent, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let P := (SpinOutput.project (V (D.parent x))).comp
    (ContinuousLinearMap.id ℝ (Amb n))
  have he : (∑ j : Fin n, z (x, j) • EuclideanSpace.single j (1 : ℝ)) =
      (WithLp.toLp 2 fun j => z (x, j) : Amb n) := by
    ext j
    simp [Pi.single_apply]
  rw [← he]
  change ∑ j : Fin n, (P (EuclideanSpace.single j 1) : Amb n) i * z (x, j) =
    (P (∑ j : Fin n, z (x, j) • EuclideanSpace.single j 1) : Amb n) i
  simp [map_sum, map_smul, mul_comm]

omit [Fintype Y] in
theorem tangent_rotate [DecidableEq X] :
    let R : Matrix (X × Fin n) (X × Fin n) ℝ := gaussianRotation r
    D.tangent (rotConfig r V) = R * D.tangent V * Rᵀ := by
  intro R
  have hR := rotation_orthogonal (X := X) r
  have h : D.tangent (rotConfig r V) * R = R * D.tangent V := by
    apply matrix_eq_of_mulVec
    intro a
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    funext ⟨x, i⟩
    rw [tangent_mulVec, gaussianRotation_apply]
    have h1 : (WithLp.toLp 2 fun j => (R *ᵥ a) (x, j) : Amb n) =
        r (WithLp.toLp 2 fun j => a (x, j)) := by
      ext j
      exact gaussianRotation_apply r a x j
    have h2 : (WithLp.toLp 2 fun j => (D.tangent V *ᵥ a) (x, j) : Amb n) =
        Bg.spinProj (V (D.parent x)) (WithLp.toLp 2 fun j => a (x, j)) := by
      ext j
      exact tangent_mulVec D V a x j
    rw [h1, h2]
    exact congrArg (fun u : Amb n => u i) (proj_rotate r _ _)
  calc
    _ = (D.tangent (rotConfig r V) * R) * Rᵀ := by
      rw [Matrix.mul_assoc, hR.2, Matrix.mul_one]
    _ = _ := by rw [h]

theorem conj_mul {I : Type*} [Fintype I] [DecidableEq I]
    {R : Matrix I I ℝ} (h : Rᵀ * R = 1) (A B : Matrix I I ℝ) :
    (R * A * Rᵀ) * (R * B * Rᵀ) = R * (A * B) * Rᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Rᵀ R, h, Matrix.one_mul]

theorem precision_rotate [DecidableEq X] [DecidableEq Y] :
    let R : Matrix (X × Fin n) (X × Fin n) ℝ := gaussianRotation r
    D.precision (rotConfig r V) = R * D.precision V * Rᵀ := by
  classical
  intro R
  have hR := rotation_orthogonal (X := X) r
  have hP := tangent_rotate D r V
  have hK := gaussianRotation_covariance r (D.kinetic + D.avgᵀ * D.avg)
  let P := D.tangent V
  let K : Matrix (X × Fin n) (X × Fin n) ℝ :=
    Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg))
  change R * K * Rᵀ = K at hK
  have hprec (U : Config Y n) :
      D.precision U = D.tangent U * K * D.tangent U + (1 - D.tangent U) := by
    unfold LiftChart.precision
    dsimp only [K]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hprec, hprec, hP]
  change (R * P * Rᵀ) * K * (R * P * Rᵀ) + (1 - R * P * Rᵀ) = _
  conv_lhs => rw [← hK]
  rw [conj_mul hR.1, conj_mul hR.1]
  have hR₂ : R * Rᵀ = 1 := hR.2
  change R * (P * K * P) * Rᵀ + (1 - R * P * Rᵀ) =
    R * (P * K * P + (1 - P)) * Rᵀ
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hR₂]

theorem gaussianCov_rotate {I : Type*} [Fintype I] [DecidableEq I]
    (s C : ℝ) (H R : Matrix I I ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    liftGaussianCov s C (R * H * Rᵀ) = R * liftGaussianCov s C H * Rᵀ := by
  have hbase : 1 - C⁻¹ • (R * H * Rᵀ) = R * (1 - C⁻¹ • H) * Rᵀ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hR']
  have hp (j : ℕ) : (1 - C⁻¹ • (R * H * Rᵀ)) ^ j =
      R * (1 - C⁻¹ • H) ^ j * Rᵀ := by
    induction j with
    | zero => simp [hR']
    | succ j ih => rw [pow_succ, ih, hbase, conj_mul hR, ← pow_succ]
  have hpoly : Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ (R * H * Rᵀ) =
      R * Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ H * Rᵀ := by
    unfold Bg.invSqrtMatrix
    simp only [hp, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  unfold liftGaussianCov
  rw [hpoly, conj_mul hR]

omit [Fintype Y] in
theorem drift_rotate [DecidableEq X] (V : Config Y n) :
    D.drift (rotConfig r V) = gaussianRotation r *ᵥ D.drift V := by
  let R : Matrix (X × Fin n) (X × Fin n) ℝ := gaussianRotation r
  have hR := rotation_orthogonal (X := X) r
  have hP := tangent_rotate D r V
  have hK := gaussianRotation_covariance r D.kinetic
  let K : Matrix (X × Fin n) (X × Fin n) ℝ := Matrix.of (spinCovCoords n D.kinetic)
  change R * K * Rᵀ = K at hK
  let a (i : X × Fin n) := (V (D.parent i.1) : Amb n) i.2
  have ha : (fun i : X × Fin n => (rotConfig r V (D.parent i.1) : Amb n) i.2) =
      R *ᵥ a := by
    funext ⟨x, i⟩
    rw [gaussianRotation_apply]
    rfl
  have hR₁ : Rᵀ * R = 1 := hR.1
  have hKr : K * R = R * K := by
    calc
      _ = (R * K * Rᵀ) * R := by rw [hK]
      _ = _ := by rw [Matrix.mul_assoc, hR₁, Matrix.mul_one]
  have hPr : D.tangent (rotConfig r V) * R = R * D.tangent V := by
    rw [hP, Matrix.mul_assoc, hR₁, Matrix.mul_one]
  have he : D.tangent (rotConfig r V) *ᵥ (K *ᵥ (R *ᵥ a)) =
      R *ᵥ (D.tangent V *ᵥ (K *ᵥ a)) := by
    rw [Matrix.mulVec_mulVec a K R, hKr, ← Matrix.mulVec_mulVec a R K,
      Matrix.mulVec_mulVec (K *ᵥ a) _ R, hPr, ← Matrix.mulVec_mulVec]
  unfold LiftChart.drift
  rw [ha, Matrix.mulVec_smul]
  change _ • (D.tangent (rotConfig r V) *ᵥ (K *ᵥ (R *ᵥ a))) =
    _ • (R *ᵥ (D.tangent V *ᵥ (K *ᵥ a)))
  rw [he]

end SigmaModel.LiftUncut

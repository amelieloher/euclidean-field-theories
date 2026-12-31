module

public import SigmaModel.Defs.Lift.Chart
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# Conjugation to the fixed common frame

The inverse in L4036–L4039 is compared in the common coordinates of L3881.
-/

public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftInverseSource

open Bg Matrix

noncomputable section

open Classical in
/-- The common chart rotation is orthogonal whenever all parent spins lie
in its nonantipodal domain. -/
theorem commonFrame_orthogonal {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (e : Sph n) (V : Config Y n)
    (h : ∀ x, -1 < inner ℝ (e : Amb n) (V (D.parent x) : Amb n)) :
    (D.commonFrame e V)ᵀ * D.commonFrame e V = 1 ∧
      D.commonFrame e V * (D.commonFrame e V)ᵀ = 1 := by
  classical
  let R := D.commonFrame e V
  have hR : Rᵀ * R = 1 := by
    ext i j
    have he : (Rᵀ * R) i j =
        ∑ t : Fin n, spinMatrix (shortestRotation e (V (D.parent i.1))) t i.2 *
          R (i.1, t) j := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, R,
        LiftChart.commonFrame, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [he, Matrix.one_apply]
    by_cases hij : i.1 = j.1
    · obtain ⟨x, k⟩ := i
      obtain ⟨y, l⟩ := j
      dsimp only at hij
      subst y
      let A := shortestRotation (e : Amb n) (V (D.parent x) : Amb n)
      have hA := (LinearMap.norm_map_iff_inner_map_map A.toLinearMap).mp
        (ShortestRotation.proof n e (V (D.parent x)) (h x)).1
      have hi := hA (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hi
      simp only [Pi.star_apply, star_trivial] at hi
      simpa [R, LiftChart.commonFrame, spinMatrix, A, EuclideanSpace.inner_single_right,
        Prod.ext_iff, eq_comm, mul_comm] using hi
    · simp [R, LiftChart.commonFrame, hij, Prod.ext_iff]
  exact ⟨hR, mul_eq_one_comm.mp hR⟩

/-- Conjugation by an orthogonal matrix commutes with the finite covariance
polynomial, including its matrix square. -/
theorem covariance_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    (s C : ℝ) (H R : Matrix I I ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    liftGaussianCov s C (Rᵀ * H * R) = Rᵀ * liftGaussianCov s C H * R := by
  let A := fun M : Matrix I I ℝ => Rᵀ * M * R
  have hmul (M N : Matrix I I ℝ) : A (M * N) = A M * A N := by
    dsimp [A]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc R Rᵀ, hR', one_mul]
  have hone : A 1 = 1 := by simpa [A] using hR
  have hpow (M : Matrix I I ℝ) (k : ℕ) : A (M ^ k) = (A M) ^ k := by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
  have hshift : 1 - C⁻¹ • A H = A (1 - C⁻¹ • H) := by
    unfold A
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR, Matrix.mul_smul, Matrix.smul_mul]
  have hroot : Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ (A H) =
      A (Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ H) := by
    unfold Bg.invSqrtMatrix
    simp only [A, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at *
    apply Finset.sum_congr rfl
    intro k _
    rw [hshift, ← hpow]
  unfold liftGaussianCov
  change _ = A _
  rw [hroot, hmul]

/-- Orthogonal changes of coordinates preserve a matrix's spectral interval. -/
theorem spectral_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    {c C : ℝ} (H R : Matrix I I ℝ) (hR : Rᵀ * R = 1)
    (hH : MatrixInSpectralInterval c C H) :
    MatrixInSpectralInterval c C (Rᵀ * H * R) := by
  have hHt : Hᵀ = H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1.eq
  refine ⟨?_, fun v => ?_⟩
  · change (Rᵀ * H * R)ᴴ = Rᵀ * H * R
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hHt, Matrix.mul_assoc]
  have hs : (∑ i, (R *ᵥ v) i ^ 2) = ∑ i, v i ^ 2 := by
    have he : v ⬝ᵥ ((Rᵀ * R) *ᵥ v) = (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hR, one_mulVec] at he
    simpa only [dotProduct, pow_two] using he.symm
  have he : v ⬝ᵥ ((Rᵀ * H * R) *ᵥ v) =
      (R *ᵥ v) ⬝ᵥ (H *ᵥ (R *ᵥ v)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have h := hH.2 (R *ᵥ v)
  rw [hs] at h
  simpa only [dotProduct] using
    (show c * (∑ i, v i ^ 2) ≤ v ⬝ᵥ ((Rᵀ * H * R) *ᵥ v) ∧
      v ⬝ᵥ ((Rᵀ * H * R) *ᵥ v) ≤ C * (∑ i, v i ^ 2) from by
        rw [he]; exact h)

end
end SigmaModel.LiftInverseSource

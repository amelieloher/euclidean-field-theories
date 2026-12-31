module

public import SigmaModel.Proofs.Exp.TransferBound.MovingLaw
public import SigmaModel.Proofs.Exp.TransferBound.MovingBudget

/-! # Difference of augmented covariance jets in common moving frames (L7087–L7092). -/

public section

namespace SigmaModel.WeightLaw

open Matrix GaussianCoordinates DensityTransferBound LiftFlatScore
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem componentwise_sub (A B : Matrix ι ι ℝ) :
    componentwise n (A - B) = componentwise n A - componentwise n B := by
  ext i j
  change (A i.1 j.1 - B i.1 j.1) * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2 =
    A i.1 j.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2 -
      B i.1 j.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2
  ring

omit [Fintype ι] [DecidableEq ι] in
private theorem componentwise_smul (a : ℝ) (A : Matrix ι ι ℝ) :
    componentwise n (a • A) = a • componentwise n A := by
  ext i j
  change (a * A i.1 j.1) * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2 =
    a * (A i.1 j.1 * (1 : Matrix (Fin n) (Fin n) ℝ) i.2 j.2)
  ring

/-- Holding the rotations fixed, the change in the projected augmented covariance is linear
in the change of its input covariance, with a uniform bound for all derivatives. -/
theorem augmentedCovariance_difference (r : ℕ) (T : ι → Sph n)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (C C' : Matrix ι ι ℝ)
    (x : E) (J t : ℝ) (hJ : 0 ≤ J) (ht : 0 ≤ t)
    (hDiff : ∀ i j, |C i j - C' i j| ≤ t)
    (hR : ∀ i, JetAt r (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      x J) :
    ∀ i j, JetAt r (fun z => extendedCov T (R z) C i j - extendedCov T (R z) C' i j) x
      (2 * ((2 ^ (6*r)*J^2+2) * (1+Fintype.card (AmbientIndex ι n) : ℝ)^4) * t) := by
  intro i j
  rcases ht.eq_or_lt with he | ht'
  · have hEq : C = C' := by
      ext p q
      have hh := hDiff p q
      rw [← he] at hh
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    subst C'
    simp only [sub_self, ← he, mul_zero]
    simpa using JetAt.const r (0 : ℝ) x
  let D := t⁻¹ • (C-C')
  have hD (p q : ι) : |D p q| ≤ 1 := by
    change |t⁻¹ * (C p q-C' p q)| ≤ 1
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht)]
    exact (mul_le_mul_of_nonneg_left (hDiff p q) (inv_nonneg.mpr ht)).trans_eq
      (inv_mul_cancel₀ ht'.ne')
  let L := (2 ^ (6*r)*J^2+2) * (1+Fintype.card (AmbientIndex ι n) : ℝ)^4
  have h₁ : JetAt r (fun z => extendedCov T (R z) D i j) x L := by
    simpa only [extendedCov, inverseRotationCov, inverseRotationMatrix, mul_one, L] using
      augmentedCovariance_jet r T
        (fun z k => (R z k).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        D x J 1 hJ le_rfl hD hR i j
  have h₂ : JetAt r (fun z => extendedCov T (R z) 0 i j) x L := by
    simpa only [extendedCov, inverseRotationCov, inverseRotationMatrix, mul_one, L] using
      augmentedCovariance_jet r T
        (fun z k => (R z k).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (0 : Matrix ι ι ℝ) x J 1 hJ le_rfl (fun p q => by simp) hR i j
  have hEq (z : E) : extendedCov T (R z) C - extendedCov T (R z) C' =
      t • (extendedCov T (R z) D - extendedCov T (R z) 0) := by
    have hC : t • D = C-C' := by
      simp [D, smul_smul, mul_inv_cancel₀ ht'.ne']
    simp only [extendedCov, inverseRotationCov, componentwise, Matrix.zero_kronecker,
      Matrix.mul_zero, Matrix.zero_mul, zero_add, add_sub_cancel_right]
    change _ = _
    have hh : componentwise n C - componentwise n C' = t • componentwise n D := by
      rw [← componentwise_sub, ← hC, componentwise_smul]
    unfold componentwise at hh
    rw [add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub, hh]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have h := (h₁.sub h₂).smul t
  rw [Real.norm_of_nonneg ht] at h
  apply (h.mono (by change t*(L+L) ≤ 2*L*t; ring_nf; exact le_rfl)).congr
  exact Filter.Eventually.of_forall fun z => by
    exact congrFun (congrFun (hEq z) i) j

end SigmaModel.WeightLaw

module

public import SigmaModel.Proofs.Lift.InverseSource.CovarianceJets
public import SigmaModel.Proofs.Lift.GaussianCompare.AngleJets

/-!
# Entrywise jets of the polynomial covariance

L3955–L3967 and L4036–L4039: operator-norm control of the inverse-root
polynomial transfers to entrywise jets at fixed precision endpoints.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise NNReal

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore
open LiftGaussianCompareAnalysis (GaussianOperator matrixOperator matrixOperator_apply
  matrixOperator_norm_le matrixOperator_spectrum)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Read the entries of a Euclidean operator as a matrix in the sup-entry norm. -/
def matrixEntries : GaussianOperator I →L[ℝ] (I → I → ℝ) :=
  ({
    toFun := fun A i j => A (EuclideanSpace.single j 1) i
    map_add' := by intro A B; ext i j; simp
    map_smul' := by intro a A; ext i j; simp
  } : GaussianOperator I →ₗ[ℝ] (I → I → ℝ)).toContinuousLinearMap

theorem matrixEntries_norm_le : ‖(matrixEntries : GaussianOperator I →L[ℝ] _)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  change ‖(fun i j => A (EuclideanSpace.single j 1) i)‖ ≤ ‖A‖
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  exact (PiLp.norm_apply_le (A (EuclideanSpace.single j 1)) i).trans
    ((A.le_opNorm _).trans (by simp))

theorem matrixEntries_operator (P : Matrix I I ℝ) :
    matrixEntries (matrixOperator P) = P := by
  ext i j
  change matrixOperator P (EuclideanSpace.single j 1) i = P i j
  rw [matrixOperator_apply]
  change (P *ᵥ Pi.single j 1) i = P i j
  rw [Matrix.mulVec_single_one]
  rfl

private theorem covariance_operator (s C : ℝ) (H : Matrix I I ℝ) :
    matrixOperator (liftGaussianCov s C H) =
      (∑ k ∈ Finset.range (⌈s ^ 2⌉₊ + 1), ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) •
        (1 - C⁻¹ • matrixOperator H) ^ k) *
      (∑ k ∈ Finset.range (⌈s ^ 2⌉₊ + 1), ((Real.sqrt C)⁻¹ * Bg.invSqrtCoeff k) •
        (1 - C⁻¹ • matrixOperator H) ^ k) := by
  simp only [matrixOperator_apply, liftGaussianCov, Bg.invSqrtMatrix, map_mul, map_sum,
    map_smul, map_pow, map_sub, map_one]

/-- Covariance polynomial comparison in entrywise jets, uniform in the degree. -/
theorem covariance_matrix_compare (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s T δ : ℝ) (H H' : E → I → I → ℝ) (w : E), 1 ≤ T →
      MatrixInSpectralInterval c C (H w) → MatrixInSpectralInterval c C (H' w) →
      JetAt r H w T → JetAt r H' w T → JetAt r (fun y => H y - H' y) w δ →
      JetAt r (fun y => liftGaussianCov s C (H y) - liftGaussianCov s C (H' y)) w
        (K * ((Fintype.card I : ℝ) ^ 2 * T) ^ r * ((Fintype.card I : ℝ) ^ 2 * δ)) := by
  let ρ : ℝ≥0 := ⟨1 - c / C, sub_nonneg.mpr ((div_le_one (hc.trans_le hcC)).2 hcC)⟩
  have hρ : ρ < 1 := sub_lt_self _ (div_pos hc (hc.trans_le hcC))
  obtain ⟨K, hK, h⟩ := finite_covariance_compare ρ hρ r C
  let a := 1 + ‖C⁻¹‖
  refine ⟨K * a ^ r * a, by dsimp [a]; positivity, ?_⟩
  intro I _ _ _ E _ _ s T δ H H' w hT hH hH' hjet hjet' hδ
  let N : ℝ := (Fintype.card I : ℝ) ^ 2
  have hN : 1 ≤ N := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hNT : 1 ≤ N * T := one_le_mul_of_one_le_of_one_le hN hT
  have ha : 1 ≤ a := le_add_of_nonneg_right (norm_nonneg _)
  let g : E → GaussianOperator I := fun y => 1 - C⁻¹ • matrixOperator (H y)
  let g' : E → GaussianOperator I := fun y => 1 - C⁻¹ • matrixOperator (H' y)
  have hgval : ‖g w‖₊ ≤ ρ := by
    exact_mod_cast (matrixOperator_spectrum hc hcC hH).2
  have hgval' : ‖g' w‖₊ ≤ ρ := by
    exact_mod_cast (matrixOperator_spectrum hc hcC hH').2
  have hmap (f : E → I → I → ℝ) (hf : JetAt r f w T) :
      JetAt r (fun y => 1 - C⁻¹ • matrixOperator (f y)) w (a * (N * T)) := by
    have hm := (hf.map matrixOperator).mono
      (mul_le_mul_of_nonneg_right matrixOperator_norm_le hf.nonneg)
    refine ((JetAt.const r (1 : GaussianOperator I) w).sub (hm.smul C⁻¹)).mono ?_
    rw [norm_one]
    dsimp [a]
    nlinarith
  have hd : JetAt r (fun y => g y - g' y) w (a * (N * δ)) := by
    have hm := (hδ.map matrixOperator).mono
      (mul_le_mul_of_nonneg_right matrixOperator_norm_le hδ.nonneg)
    have hm' := hm.smul (-C⁻¹)
    refine (hm'.mono ?_).congr ?_
    · rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (mul_nonneg (by positivity) hδ.nonneg)
    · exact Filter.Eventually.of_forall fun y => by
        dsimp [g, g']
        have he : matrixOperator (H y - H' y) =
            matrixOperator (H y) - matrixOperator (H' y) :=
          (matrixOperator : (I → I → ℝ) →L[ℝ] GaussianOperator I).map_sub _ _
        rw [he, neg_smul, smul_sub, neg_sub]
        abel
  have hj := h ⌈s ^ 2⌉₊ g g' w (a * (N * T)) (a * (N * δ))
    (one_le_mul_of_one_le_of_one_le ha hNT) hgval hgval' (hmap H hjet) (hmap H' hjet') hd
  have hj' := (hj.map matrixEntries).mono
    (mul_le_of_le_one_left hj.nonneg matrixEntries_norm_le)
  refine (hj'.congr ?_).mono ?_
  · exact Filter.Eventually.of_forall fun y => by
      change _ = matrixEntries (_ - _)
      dsimp only [g, g']
      rw [map_sub, ← covariance_operator s C (H y), ← covariance_operator s C (H' y),
        matrixEntries_operator, matrixEntries_operator]
      rfl
  · dsimp [N]
    rw [mul_pow]
    ring_nf
    exact le_rfl

end
end SigmaModel.LiftInverseSource

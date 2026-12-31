module

public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Star.Module

/-!
# Local coordinates for recentering rotation derivatives (L1507–L1514)

The inverse of the exponential at the identity takes nearby orthogonal operators
to skew operators. It gives a common local parameter neighborhood for the test jets.
-/

public section

namespace SigmaModel.DensityTransferBound

open ObsJets Bg ContinuousLinearMap NormedSpace Filter
open scoped Topology Matrix.Norms.Operator

noncomputable section

private theorem exp_strict (n : ℕ) :
    HasStrictFDerivAt (exp : SpinEnd n → SpinEnd n)
      (ContinuousLinearEquiv.refl ℝ (SpinEnd n)).toContinuousLinearMap 0 :=
  hasStrictFDerivAt_exp_zero

private def logNear (n : ℕ) : SpinEnd n → SpinEnd n :=
  (exp_strict n).localInverse exp (ContinuousLinearEquiv.refl ℝ (SpinEnd n)) 0

private theorem logNear_id (n : ℕ) : logNear n 1 = 0 := by
  simpa only [logNear, exp_zero] using (exp_strict n).localInverse_apply_image

private theorem logNear_smooth (n : ℕ) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (logNear n) 1 := by
  have he : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (exp : SpinEnd n → SpinEnd n) 0 :=
    (exp_analytic (𝕂 := ℝ) 0).contDiffAt
  simpa only [logNear, ContDiffAt.localInverse, exp_zero] using
    he.to_localInverse (exp_strict n).hasFDerivAt (by simp)

private theorem logNear_exp (n : ℕ) :
    ∀ᶠ M in nhds (1 : SpinEnd n), exp (logNear n M) = M := by
  simpa only [logNear, exp_zero] using (exp_strict n).eventually_right_inverse

private theorem logNear_skew (n : ℕ) :
    ∀ᶠ M in nhds (1 : SpinEnd n), star M * M = 1 → star (logNear n M) = -logNear n M := by
  let : ContinuousStar (SpinEnd n) := ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ)
    (E := Amb n) (F := Amb n)).continuous⟩
  have hl : Tendsto (logNear n) (nhds 1) (nhds 0) :=
    logNear_id n ▸ (logNear_smooth n).continuousAt
  have hs : Tendsto (fun M => star (logNear n M)) (nhds 1) (nhds 0) := by
    have hz : star (0 : SpinEnd n) = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, map_zero]
    simpa only [hz] using hl.star
  have hn : Tendsto (fun M => -logNear n M) (nhds 1) (nhds 0) := by
    simpa only [neg_zero] using hl.neg
  filter_upwards [logNear_exp n, hs.eventually (exp_strict n).eventually_left_inverse,
    hn.eventually (exp_strict n).eventually_left_inverse] with M hM hs hn ho
  let A := logNear n M
  have hcomm : Commute A (-A) := (Commute.refl A).neg_right
  let : NormedAlgebra ℚ (SpinEnd n) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hinv : exp A * exp (-A) = 1 := by
    rw [← exp_add_of_commute hcomm, add_neg_cancel, exp_zero]
  have he : exp (star A) = exp (-A) := by
    rw [← star_exp, show exp A = M from hM]
    calc
      _ = star M * (exp A * exp (-A)) := by rw [hinv, mul_one]
      _ = _ := by rw [hM, ← mul_assoc, ho, one_mul]
  exact hs.symm.trans ((congrArg (logNear n) he).trans hn)

/-- A smooth local logarithm valued in skew matrices. -/
theorem exists_logSkew (n : ℕ) :
    ∃ L : SpinEnd n → Skew n, L 1 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) L 1 ∧
      ∀ᶠ M in nhds (1 : SpinEnd n), star M * M = 1 → exp (matrixEnd n (L M)) = M := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let P := (skewAdjointPart ℝ (A := Matrix (Fin n) (Fin n) ℝ)).comp
    (matrixEnd n).symm.toLinearMap
  let T : SpinEnd n →ₗ[ℝ] Skew n :=
    { toFun := fun A => ⟨(P A : Matrix (Fin n) (Fin n) ℝ), (P A).property⟩
      map_add' := fun A B => Subtype.ext (by
        change (P (A + B) : Matrix (Fin n) (Fin n) ℝ) = P A + P B
        rw [map_add]
        rfl)
      map_smul' := fun c A => Subtype.ext (by
        change (P (c • A) : Matrix (Fin n) (Fin n) ℝ) = c • (P A : Matrix (Fin n) (Fin n) ℝ)
        rw [map_smul]
        rfl) }
  refine ⟨T ∘ logNear n, by rw [Function.comp_apply, logNear_id, map_zero],
    T.toContinuousLinearMap.contDiff.contDiffAt.comp 1 (logNear_smooth n), ?_⟩
  filter_upwards [logNear_exp n, logNear_skew n] with M hM hsk ho
  have h : matrixEnd n (T (logNear n M) : Skew n) = logNear n M := by
    change matrixEnd n (skewAdjointPart ℝ ((matrixEnd n).symm (logNear n M)) :
      Matrix (Fin n) (Fin n) ℝ) = logNear n M
    rw [skewAdjointPart_apply_coe, map_smul, map_sub, matrixEnd_star,
      AlgEquiv.apply_symm_apply, hsk ho]
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, invOf_mul_self, one_smul]
  simpa only [Function.comp_apply, h] using hM
end

end SigmaModel.DensityTransferBound

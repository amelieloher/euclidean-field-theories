module

public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Rotation parameters for `DensityTransferSmooth` (L1487–L1491, L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open Filter NormedSpace ObsJets
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section

private theorem exp_cancel {n : ℕ} (x : SpinEnd n) :
    exp x * exp (-x) = 1 := by
  let : NormedAlgebra ℚ (SpinEnd n) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]

private theorem exp_contDiff {n : ℕ} :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (exp : SpinEnd n → SpinEnd n) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt

private theorem expStrict {n : ℕ} :
    HasStrictFDerivAt (exp : SpinEnd n → SpinEnd n)
      (ContinuousLinearEquiv.refl ℝ (SpinEnd n)).toContinuousLinearMap 0 :=
  hasStrictFDerivAt_exp_zero

private def localLog (n : ℕ) : SpinEnd n → SpinEnd n :=
  HasStrictFDerivAt.localInverse exp (ContinuousLinearEquiv.refl ℝ (SpinEnd n)) 0 expStrict

private theorem localLog_one (n : ℕ) : localLog n 1 = 0 := by
  simpa only [localLog, exp_zero] using (expStrict (n := n)).localInverse_apply_image

private theorem localLog_smooth (n : ℕ) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (localLog n) 1 := by
  have he := exp_contDiff (n := n) |>.contDiffAt (x := 0)
  simpa only [localLog, ContDiffAt.localInverse, exp_zero] using
    he.to_localInverse expStrict.hasFDerivAt (by simp)

private theorem localLog_spec (n : ℕ) :
    ∀ᶠ x in 𝓝 (1 : SpinEnd n), exp (localLog n x) = x := by
  simpa only [localLog, exp_zero] using (expStrict (n := n)).eventually_right_inverse

private def adjointMap (n : ℕ) : SpinEnd n →L[ℝ] SpinEnd n :=
  let e := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Amb n) (F := Amb n)
  e.toContinuousLinearEquiv.toContinuousLinearMap

private theorem adjointMap_apply (n : ℕ) (x : SpinEnd n) : adjointMap n x = star x := rfl

private instance {n : ℕ} : ContinuousStar (SpinEnd n) :=
  ⟨by simpa only [show (adjointMap n : SpinEnd n → SpinEnd n) = star from
    funext (adjointMap_apply n)] using (adjointMap n).continuous⟩

private theorem localLog_skew (n : ℕ) :
    ∀ᶠ x in 𝓝 (1 : SpinEnd n), star x * x = 1 → star (localLog n x) = -localLog n x := by
  have hl : Tendsto (localLog n) (𝓝 1) (𝓝 0) :=
    localLog_one n ▸ (localLog_smooth n).continuousAt
  have hs : Tendsto (fun x => star (localLog n x)) (𝓝 1) (𝓝 0) :=
    by simpa only [← adjointMap_apply, map_zero] using hl.star
  have hn : Tendsto (fun x => -localLog n x) (𝓝 1) (𝓝 0) := by simpa using hl.neg
  filter_upwards [localLog_spec n,
    hs.eventually (expStrict (n := n)).eventually_left_inverse,
    hn.eventually (expStrict (n := n)).eventually_left_inverse] with x hx ha hb horth
  have h : exp (star (localLog n x)) = exp (-localLog n x) := by
    rw [← star_exp, hx]
    calc
      star x = star x * (x * exp (-localLog n x)) := by
        have hc := exp_cancel (localLog n x)
        rw [hx] at hc
        rw [hc, mul_one]
      _ = exp (-localLog n x) := by rw [← mul_assoc, horth, one_mul]
  exact ha.symm.trans ((congrArg (localLog n) h).trans hb)

private def skewPart (n : ℕ) : SpinEnd n →L[ℝ] Skew n :=
  let S : SpinEnd n →L[ℝ] SpinEnd n := (2 : ℝ)⁻¹ •
    (ContinuousLinearMap.id ℝ (SpinEnd n) - adjointMap n)
  let M := (matrixEnd n).symm.toLinearEquiv.toContinuousLinearEquiv
  (M.toContinuousLinearMap.comp S).codRestrict
    (skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) fun x => by
    change (matrixEnd n).symm (S x) ∈ skewAdjoint _
    apply skewAdjoint.mem_iff.mpr
    apply (matrixEnd n).injective
    rw [matrixEnd_star, map_neg, AlgEquiv.apply_symm_apply]
    simp only [S, smul_apply, sub_apply, ContinuousLinearMap.id_apply, adjointMap_apply]
    rw [← adjointMap_apply, map_smul, map_sub]
    simp only [adjointMap_apply, star_star]
    calc
      (2 : ℝ)⁻¹ • (star x - x) = (2 : ℝ)⁻¹ • -(x - star x) := by
        rw [neg_sub]
      _ = -((2 : ℝ)⁻¹ • (x - star x)) := smul_neg _ _

private theorem skewPart_eq {n : ℕ} (x : SpinEnd n) (hx : star x = -x) :
    matrixEnd n (skewPart n x : Matrix (Fin n) (Fin n) ℝ) = x := by
  change matrixEnd n ((matrixEnd n).symm ((2 : ℝ)⁻¹ • (x - adjointMap n x))) = x
  rw [adjointMap_apply]
  rw [AlgEquiv.apply_symm_apply, hx, sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
  norm_num

/-- A smooth skew logarithm for rotation products close to the identity. -/
theorem exists_skewLog (n : ℕ) :
    ∃ L : SpinEnd n → Skew n, L 1 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) L 1 ∧
      ∀ᶠ x in 𝓝 (1 : SpinEnd n), star x * x = 1 →
        exp (matrixEnd n (L x : Matrix (Fin n) (Fin n) ℝ)) = x := by
  refine ⟨skewPart n ∘ localLog n, by simp [localLog_one], ?_, ?_⟩
  · apply (skewPart n).contDiff.contDiffAt.comp
    exact localLog_smooth n
  · filter_upwards [localLog_spec n, localLog_skew n] with x hx hs horth
    exact (congrArg exp (skewPart_eq _ (hs horth))).trans hx

end

end SigmaModel.TransferSmooth





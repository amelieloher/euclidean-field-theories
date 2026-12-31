module

public import SigmaModel.Proofs.Tools.Jet.Conversions
public import Mathlib.Analysis.Normed.Lp.Matrix
public import SigmaModel.Proofs.Exp.TransferBound.Budget

/-! # Converting finite entry bounds into matrix jets and back (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore
open scoped Matrix Matrix.Norms.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Entrywise jets give a matrix jet. -/
theorem matrix_pointJet {r : ℕ} {x : E} {A : ℝ} (hA : 0 ≤ A)
    (M : E → Matrix I J ℝ) (hM : ∀ i j, JetAt r (fun z => M z i j) x A) :
    JetAt r M x ((Fintype.card I : ℝ)*Fintype.card J*A) := by
  let S (i : I) (j : J) := Matrix.single i j (1 : ℝ)
  have hS (i : I) (j : J) : ‖S i j‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro a b
    simp only [S, Matrix.single, Matrix.of_apply]
    split <;> norm_num
  have h (i : I) (j : J) :
      JetAt r (fun z => M z i j • S i j) x A := by
    let L : ℝ →L[ℝ] (I → J → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (S i j)
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro a
      change ‖a • S i j‖ ≤ 1*‖a‖
      rw [norm_smul, one_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hS i j) (norm_nonneg a)
    exact ((hM i j).map L).mono (mul_le_of_le_one_left hA hL)
  have hh (i : I) := JetAt.sum Finset.univ (fun j _ => h i j)
  have h' := JetAt.sum Finset.univ (fun i _ => hh i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h'
  have h'' := h'.mono (show (Fintype.card I : ℝ)*(Fintype.card J*A) ≤
      (Fintype.card I : ℝ)*Fintype.card J*A by rw [mul_assoc])
  apply h''.congr
  exact Filter.Eventually.of_forall fun z => by
    ext a b
    simp [S, Matrix.single, Matrix.sum_apply, ite_and]

omit [DecidableEq I] [DecidableEq J] in
/-- The coordinate evaluation on a matrix has norm at most one. -/
theorem matrix_entry_pointJet {r : ℕ} {x : E} {A : ℝ}
    {M : E → Matrix I J ℝ} (hM : JetAt r M x A) (i : I) (j : J) :
    JetAt r (fun z => M z i j) x A := by
  let L : (I → J → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro M
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
      using (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
  exact (hM.map L).mono (mul_le_of_le_one_left hM.nonneg hL)

end SigmaModel.WeightLaw

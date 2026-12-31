module

public import SigmaModel.Proofs.Spin.ActionExpansion.Gram
public import SigmaModel.Proofs.Spin.ActionExpansion.GramCoordinates
import Mathlib.Tactic.Ring

/-!
# Leading terms for SpinActionExpansion

The kinetic and observation derivatives in the Gram entries give the
Gaussian form in L3324. Their next derivatives give the quartics in L3477.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kinetic_linear (u : J → E) (i j : J) :
    fderiv ℝ (gramSpin i j) 0 (localGram u) = -‖u i - u j‖ ^ 2 / 2 := by
  rw [(gramSpin_hasFDerivAt i j).fderiv]
  simp [gramSpinLinear, gramEntry, localGram, norm_sub_sq_real]
  ring

theorem observation_linear (w : J → ℝ) (hw : ∑ j, w j = 1) (y : J) (u : J → E) :
    fderiv ℝ (gramObservation w y) 0 (localGram u) =
      ‖u y - ∑ j, w j • u j‖ ^ 2 / 2 := by
  rw [(gramObservation_hasFDerivAt hw y).fderiv, gramObservationLinear_apply hw]
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ j, w j • u j)]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  simp only [localGram, real_inner_self_eq_norm_sq, Finset.mul_sum]
  have he : (∑ i, ∑ j, w i * w j * inner ℝ (u i) (u j)) =
      ∑ i, ∑ j, w i * (w j * inner ℝ (u i) (u j)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have ht : (∑ i, 2 * (w i * inner ℝ (u y) (u i))) = 2 * ∑ i, w i * inner ℝ (u y) (u i) :=
    (Finset.mul_sum _ _ _).symm
  rw [he, ht]
  ring

end

end SigmaModel.SpinActionExpansion

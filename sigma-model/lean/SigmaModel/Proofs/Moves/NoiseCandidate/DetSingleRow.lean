module

public import SigmaModel.Proofs.Prob.ChartJacobian.BlockDet
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# CompactNoiseCandidate: determinant of a map which changes one coordinate (P2:L1722)

A general lemma on `Z → E`, used for the area Jacobian of the flow of one observation.
-/

public section

namespace SigmaModel.CompactNoiseCandidate

/-- A linear map which changes one coordinate only has the determinant of its diagonal block
there. -/
theorem det_single_row {Z E : Type*} [Fintype Z] [DecidableEq Z] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (z₀ : Z) (A : (Z → E) →ₗ[ℝ] (Z → E)) (D : E →ₗ[ℝ] E)
    (h₁ : ∀ h w, w ≠ z₀ → A h w = h w) (h₂ : ∀ y, A (Pi.single z₀ y) z₀ = D y) :
    LinearMap.det A = LinearMap.det D := by
  let e : (Z → E) ≃ₗ[ℝ] ({w // w ≠ z₀} → E) × E :=
    { toFun := fun h => (fun w => h w.1, h z₀)
      invFun := fun p w => if hw : w = z₀ then p.2 else p.1 ⟨w, hw⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun h => by
        funext w
        by_cases hw : w = z₀
        · subst hw
          exact dite_eq_left rfl
        · exact dite_eq_right hw
      right_inv := fun p => by
        refine Prod.ext (funext fun w => ?_) ?_
        · exact dite_eq_right w.2
        · exact dite_eq_left rfl }
  have hsymm : ∀ y : E, e.symm (0, y) = Pi.single z₀ y := by
    intro y
    funext w
    change (if _ : w = z₀ then y else 0) = _
    by_cases hw : w = z₀
    · subst hw
      rw [dite_eq_left rfl, Pi.single_eq_same]
    · rw [dite_eq_right hw, Pi.single_eq_of_ne hw]
  have h := ProbChart.det_block_lower (e.toLinearMap.comp (A.comp e.symm.toLinearMap))
    LinearMap.id D (fun x => ?_) (fun y => ?_)
  · rw [LinearMap.det_id, one_mul] at h
    rw [← h]
    exact (LinearMap.det_conj A e).symm
  · funext w
    change A (e.symm x) w.1 = x.1 w
    rw [h₁ _ _ w.2]
    exact dite_eq_right w.2
  · change A (e.symm (0, y)) z₀ = D y
    rw [hsymm, h₂]

end SigmaModel.CompactNoiseCandidate

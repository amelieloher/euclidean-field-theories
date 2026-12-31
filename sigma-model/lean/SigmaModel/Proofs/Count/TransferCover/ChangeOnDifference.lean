module

public import SigmaModel.Proofs.Count.TransferCover.GatherDifference

/-! Combining the folded affine and kinetic changes with the gathered
smooth errors (L7023–L7027). -/

public section

namespace SigmaModel

variable {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜] {n : ℕ}

/-- The literal support coefficient of the total mask change inherits the
tolerances of the short smooth values and of the folded affine/kinetic list. -/
theorem Restoration.changeOn_sub_le (R S : Restoration 𝕜 n)
    (hM : R.M = S.M) (hu : R.u = S.u) (T : Periods G)
    (F H : TermFamily 𝕜 n G) (P : Finset G) (V : Config G n)
    (η : ℝ) (hη : 0 ≤ η)
    (hF : ∀ Y Q E, T.Short R.u E V → ‖F Y Q E V - H Y Q E V‖ ≤ η)
    (hC : ∀ Y Q E, T.Short R.u E V →
      ‖T.foldTerms R.counter Y Q E V - T.foldTerms S.counter Y Q E V‖ ≤ η)
    (hR : ∀ Y ∈ P, ‖T.foldChanges R.restChange Y P V -
      T.foldChanges S.restChange Y P V‖ ≤ η) :
    ‖R.changeOn T F P V - S.changeOn T H P V‖ ≤
      ∑ Y ∈ P, (((T.ball R.M Y).powerset.card : ℝ) *
        (T.bondsIn (T.ball R.M Y)).powerset.card * (2 * η) + η) := by
  unfold Restoration.changeOn
  rw [← hM, ← hu, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro Y hY
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hR Y hY))
  apply TermFamily.gatherChange_sub_le
  · positivity
  · intro Q _ E _ hE
    change ‖(F Y Q E V - T.foldTerms R.counter Y Q E V) -
      (H Y Q E V - T.foldTerms S.counter Y Q E V)‖ ≤ 2 * η
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hF Y Q E hE, hC Y Q E hE])

end SigmaModel

module

public import SigmaModel.Statements.Cluster.Expansion

/-!
`ScreenPosteriorSymmetry` at L6174–L6175. The finite reindexing argument comes from the
same repository's earlier development.
-/

public section

namespace SigmaModel

theorem ScreenPosteriorSymmetry.proof : ScreenPosteriorSymmetry.Stmt := by
  classical
  intro V _ _ ball W hs hl J C
  let R : V → Prop := fun x => ∃ y ∈ C, screenConnected ball J y x
  have hflip : ∀ g x, screenFlip ball J C g x = if R x then 1 + g x else g x := by
    intro g x
    simp only [screenFlip, R]
  let T : ScreenLabels V ≃ ScreenLabels V :=
    { toFun := screenFlip ball J C
      invFun := fun g x => if R x then -1 + g x else g x
      left_inv := fun g => by
        funext x
        simp only [hflip]
        split_ifs <;> simp
      right_inv := fun g => by
        funext x
        simp only [hflip]
        split_ifs <;> simp }
  refine ⟨T, fun g => rfl, fun g => ?_⟩
  change screenPosteriorWeight W J (screenFlip ball J C g) = _
  unfold screenPosteriorWeight
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  congr 2
  by_cases h : ∃ x ∈ ball v, R x
  · obtain ⟨x, hx, y, hy, hc⟩ := h
    rw [← hs v 1 g]
    refine hl v _ _ fun z hz => ?_
    have : R z := ⟨y, hy, hc.tail ⟨v, hv, hx, hz⟩⟩
    simp [hflip, this, screenShift]
  · push Not at h
    exact hl v _ _ fun z hz => by simp [hflip, h z hz]

end SigmaModel

module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkFamily

/-! # Fixed-region transport of the finite walk sums (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.WalkFamily

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'}

private theorem rowSum_fixed (X : StepOn ℝ n G G') (s : StepState n G G')
    (h : RegionalAgreement X X₀) (R : Finset G') (o : G')
    (f : X.freeIn s R → ℝ) :
    (∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f x else 0) =
      ∑ x : X₀.freeIn s R, if X₀.T.blockOf X₀.g X₀.T' x = o then
        f ⟨x,(h.freeIn s R).symm ▸ x.property⟩ else 0 := by
  let F : X.freeIn s R → ℝ := fun x => if X.T.blockOf X.g X.T' x = o then f x else 0
  refine (sum_transport _ _ (h.freeIn s R) F).trans ?_
  apply Finset.sum_congr rfl
  intro x _
  have hb : X.T.blockOf X.g X.T' x = X₀.T.blockOf X₀.g X₀.T' x := by
    rw [h.fine,h.grid,h.coarse]
  unfold F
  change (if X.T.blockOf X.g X.T' x = o then _ else 0) = _
  rw [hb]

/-- Reindex each retained set in the inclusion-exclusion formula. -/
theorem walkSum_fixed (X : StepOn ℝ n G G') (s : StepState n G G')
    (h : RegionalAgreement X X₀) (o : G') (P₀ : Finset G')
    (f : (R : Finset G') → X.freeIn s R → ℝ) :
    X.walkSum s f o P₀ = ∑ R : P₀.powerset, (-1)^(P₀ \ R.1).card *
      ∑ x : X₀.freeIn s R, if X₀.T.blockOf X₀.g X₀.T' x = o then
        f R ⟨x,(h.freeIn s R).symm ▸ x.property⟩ else 0 := by
  let F : Finset G' → ℝ := fun R => (-1)^(P₀ \ R).card *
    ∑ x : X.freeIn s R, if X.T.blockOf X.g X.T' x = o then f R x else 0
  calc
    X.walkSum s f o P₀ = ∑ R : P₀.powerset, F R := (Finset.sum_coe_sort _ F).symm
    _ = _ := Finset.sum_congr rfl fun R _ =>
      congrArg (fun a : ℝ => (-1)^(P₀ \ R.1).card*a) (rowSum_fixed X s h R o (f R))

end SigmaModel.WeightFactor.WalkFamily

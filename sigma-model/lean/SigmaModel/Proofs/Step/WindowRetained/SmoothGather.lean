module

public import SigmaModel.Proofs.Step.WindowRetained.Gather
public import SigmaModel.Proofs.Step.Tail.SinglesAlgebra

/-! The smooth singleton subtraction in LowWindowRetainedBound, L2008–L2012. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- The smooth singleton sum with the ball keys can be collected over the support alone. -/
theorem smooth_singletons_sum (Y : G') (P : Finset G') (V : Config G' n)
    (hV : ∀ f ∈ X.T'.bondsIn P, ‖X.T'.diff V f‖ < 4 * X.u') :
    -(∑ Q ∈ P.powerset, ∑ E ∈ (X.T'.bondsIn P).powerset, X.smoothSingles Y Q E V) =
      ∑ Q ∈ P.powerset,
        ∑ R ∈ Q.powerset.filter (fun R => X.supp (.term .smooth Y R 0) = Q),
          X.weightIn Q {StepLabel.term .smooth Y R 0} V := by
  classical
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro Q hQ
  have hb : X.T'.bondsIn Q ⊆ X.T'.bondsIn P := by
    intro e he
    simp only [Periods.bondsIn, mem_filter, mem_product] at he ⊢
    exact ⟨⟨(mem_powerset.mp hQ) he.1.1, he.1.2⟩, (mem_powerset.mp hQ) he.2⟩
  rw [sum_eq_single (X.T'.bondsIn Q)]
  · rw [StepTail.singles_sum X Y Q _ V (fun e he => hV e (hb he)), ite_eq_left rfl, neg_neg]
  · intro E hE hne
    rw [StepTail.singles_sum X Y Q E V (fun e he => hV e (mem_powerset.mp hE he)),
      ite_eq_right hne, neg_zero]
  · exact fun h => (h (mem_powerset.mpr hb)).elim

end SigmaModel.WindowRetained

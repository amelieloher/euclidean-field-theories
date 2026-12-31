module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Step.OrbitDomination.Masked

/-! Removal of ordinary cutoffs on the calm event, LowWindowRetainedBound, L2026. -/

public section

namespace SigmaModel.WindowRetained

open Classical

/-- All angle cutoffs are one when their free sites lie in the smaller chart. -/
theorem att_one_of_small {𝕜 G G' : Type} [RCLike 𝕜]
    [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (P : Finset G')
    (hKu : 0 < X.Kc * X.u)
    (h : ∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
      X.turnSq s.V s.q x ≤ (2 * X.Kc * X.u) ^ 2) :
    X.att s P = 1 := by
  unfold StepOn.att
  apply Finset.prod_eq_one
  intro x hx
  obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
  unfold StepOn.cutB
  exact OrbitDomination.cutoff_one (by nlinarith [sq_pos_of_pos hKu]) (h x hx hx')

/-- For an unmarked region the graph cutoff is identically one whenever all its
chords have length at most half the incoming scale. -/
theorem graphMask_one_of_short {𝕜 G G' : Type} [RCLike 𝕜]
    [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (E : Finset (EdgeOf G))
    (hu : 0 < X.u) (hm : s.m = ∅)
    (h : ∀ e ∈ E, ‖X.T.diff s.q e‖ ≤ X.u / 2) :
    X.graphMask s E = 1 := by
  unfold StepOn.graphMask
  have hn : ∀ e ∈ E, ¬ X.Near s.m 14 (X.T.bondPlace e) := by
    simp [hm, StepOn.Near, IsNear]
  rw [ite_eq_left hn]
  apply Finset.prod_eq_one
  intro e he
  apply OrbitDomination.cutoff_one
  · nlinarith [sq_pos_of_pos hu]
  · exact pow_le_pow_left₀ (norm_nonneg _) (h e he) 2

end SigmaModel.WindowRetained

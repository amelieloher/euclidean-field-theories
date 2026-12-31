module

public import SigmaModel.Proofs.Count.TransferSmooth.Gather
public import SigmaModel.Proofs.Step.FoldTerm.Proof
public import SigmaModel.Proofs.Step.RawAway.Bounds
public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! # Transport the counterterm difference to the period and gather (L7015–L7021). -/

public section

namespace SigmaModel.CountTransfer

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}

theorem gather_congr_test {T : Periods G} {M : ℕ} {u : ℝ} {F H : TermFamily 𝕜 n G}
    (he : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → F o P E q = H o P E q)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) :
    F.gather T M o P E q = H.gather T M o P E q := by
  classical
  unfold TermFamily.gather
  split_ifs with hin heq
  · apply Finset.sum_congr rfl
    intro P' hP'
    apply Finset.sum_congr rfl
    intro E' hE'
    apply he
    intro e h
    exact hq e (heq.2 ▸ (Finset.mem_powerset.mp hE' h))
  · rfl
  · exact he o P E q hq

end SigmaModel.CountTransfer


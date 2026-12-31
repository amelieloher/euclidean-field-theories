module

public import SigmaModel.Proofs.Count.RawTail.Proof
public import SigmaModel.Proofs.Count.Distance.Distance

/-! # CountRuleRawNearPart (L7062–L7092)

Combine the two truncation tails with the retained-pattern comparison.
The cover comparison uses the full smooth comparison at the same exponent.
-/

public section

namespace SigmaModel

theorem CountRuleRawNearPart.proof_of (hk : CountRuleRawKeptNear.Stmt) :
    CountRuleRawNearPart.Stmt := by
  have ht : CountRuleRawTail.Stmt := CountRuleRawTail.proof
  have htri : CountRawTriangle.Stmt := CountRawTriangle.proof
  have h0 : ∀ p : ℝ, 32 ≤ p → CountRuleRawNearPart.At false p := fun p hp =>
    @countRuleRawNearPart p false (ht p hp false) (hk p hp false)
      (fun h => Bool.noConfusion h) @htri
  exact fun p hp cover =>
    @countRuleRawNearPart p cover (ht p hp cover) (hk p hp cover) (fun _ => h0 p hp) @htri

end SigmaModel

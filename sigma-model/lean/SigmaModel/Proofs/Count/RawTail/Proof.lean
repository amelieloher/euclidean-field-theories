module

public import SigmaModel.Proofs.Count.RawTail.SmoothCase
public import SigmaModel.Proofs.Count.RawTail.CoverCase
import SigmaModel.Proofs.Count.RawTail.Inputs
import SigmaModel.Proofs.Count.RawTail.ScaleInput

/-! CountRuleRawTail, the smooth and signed cover estimates of L7062–L7071. -/

public section

namespace SigmaModel

theorem CountRuleRawTail.proof : CountRuleRawTail.Stmt := by
  obtain ⟨hS, hL, hB⟩ := CountRawTail.inputs CountRawTail.scaleInput
  intro p hp cover
  cases cover
  · exact @CountRawTail.smooth_case p hp hS hL hB
  · exact @CountRawTail.cover_case p hp hS hL hB

end SigmaModel

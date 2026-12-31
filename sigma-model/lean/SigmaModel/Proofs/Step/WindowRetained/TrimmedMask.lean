module

public import SigmaModel.Proofs.Step.WindowRetained.TrimmedSample

/-! The attachment mask only reads its own trimmed field,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (B P : Finset G') (V : Config G' n)
  (Z : X.free B ∅ × Fin n → ℝ)

theorem trimmed_att_eq :
    X.att ⟨B,∅,V,trimmedSample X B P V Z⟩ P = X.att (X.calmState B V Z) P := by
  unfold StepOn.att
  apply Finset.prod_congr rfl
  intro x hx
  simp only [StepOn.turnSq,trimmedSample,ite_eq_left hx]
  rfl

end SigmaModel.WindowRetained

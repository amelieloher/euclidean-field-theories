module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Exp.TransferBound.Chart
public import SigmaModel.Proofs.Exp.TransferSmooth.Graph
public import SigmaModel.Proofs.Exp.TransferSmooth.Transport
public import SigmaModel.Proofs.Exp.LargeStep.Chart

/-! Explicit scalar paths with a common pole for LowWindowRetainedBound, L2036–L2038. -/

public section

namespace SigmaModel.WindowRetained

/-- With no fixed spins the affine mean depends only on the output. -/
theorem mu_unmarked {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (B : Finset G') (V : Config G' n)
    (q : Config G n) (x : G) :
    X.mu ⟨B, ∅, V, q⟩ x = X.mu ⟨B, ∅, V, X.parent V⟩ x := by
  classical
  have hnear (t : ℝ) (a : Lattice) : ¬ X.Near ∅ t a := by
    simp [StepOn.Near, IsNear]
  have hf : X.fixed B ∅ = ∅ := by simp [StepOn.fixed, hnear]
  unfold StepOn.mu
  split
  · congr 2
    funext r
    simp [StepOn.affine, hf]
  · rfl

end SigmaModel.WindowRetained

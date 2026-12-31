module

public import SigmaModel.Proofs.Drift.FoldedJets.NormalizedIntegral

/-! Tangency of the scaled conditional Gaussian sample, L2219–2236. -/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix

noncomputable section

theorem scaled_sample_tangent {X R : Type} [Fintype X] [Fintype R]
    [DecidableEq X] {n : ℕ}
    (T : X → Sph n) (D : Matrix R X ℝ) (C : Matrix X X ℝ) (F : R → Amb n)
    (hC : C.PosDef) (hD : (Dᵀ * D).PosDef) (Z : X × Fin n → ℝ) (x : X) :
    inner ℝ (T x : Amb n) (sampleScaled T D C F Z x) = 0 := by
  have h := (TangentIntegral.proof X R n T D C F 1 (fun _ => 0)
    hC hD zero_lt_one measurable_const ⟨0,fun _ => by simp⟩).1 Z x
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  simpa only [Real.sqrt_one, inv_one, sampleScaled] using h

end

end SigmaModel.DriftFoldedJets

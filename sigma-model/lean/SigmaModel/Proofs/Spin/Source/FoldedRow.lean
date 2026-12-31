module

public import SigmaModel.Proofs.Exp.BondTerms.Fold
public import SigmaModel.Proofs.Exp.FarResidual.Cancellation

/-!
# Composed rows before truncation
L3493. Applying the original row to a periodically folded prediction
equals the composed plane row applied to the periodically lifted field.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus ObsFold

/-- An absolutely summable row can be viewed as a kernel with one output. -/
theorem singleton_row_absBound {I : Type} (p : I → ℝ)
    (hp : Summable (fun i => ‖p i‖)) : AbsBound (fun (_ : Unit) i => p i) := by
  let M := ∑' i, ‖p i‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨M, M, hM, hM, ?_, ?_⟩
  · intro x
    simpa only [zero_mul, Real.exp_zero, one_mul] using
      And.intro hp (le_refl M)
  · intro y
    simp only [zero_mul, Real.exp_zero, one_mul]
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype, M] using hp.le_tsum y (fun i _ => norm_nonneg (p i))

end SigmaModel.SpinSource

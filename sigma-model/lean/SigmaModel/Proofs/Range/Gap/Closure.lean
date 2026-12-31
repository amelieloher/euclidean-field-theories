module

public import SigmaModel.Statements.Range.Gap
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.LocalCore
public import SigmaModel.Proofs.Range.Gap.Variance

/-!
# RelaxGapClosure (P2:L6330)

The smooth-cylinder Poincaré bound extends to the closed gradient graph by
continuity of the variance and of the squared form norm.

-/

public section

open MeasureTheory Set

namespace SigmaModel

theorem RelaxGapClosure.proof : RelaxGapClosure.Stmt := by
  intro ι _ n μ _ K _ h p hp
  change p ∈ (gradGraph μ : Set _) at hp
  rw [gradGraph_eq_closure_local] at hp
  refine closure_minimal
    (t := {p : WithLp 2 (FunL2 μ × FormL2 μ) | varL2 μ p.fst ≤ K * ‖p.snd‖ ^ 2})
    ?_ ?_ hp
  · rintro v ⟨F, hF, hd⟩
    exact h F v hF hd
  · exact isClosed_le
      (RelaxGap.continuous_var.comp (WithLp.continuous_fst 2 _ _))
      (continuous_const.mul ((WithLp.continuous_snd 2 _ _).norm.pow 2))

end SigmaModel

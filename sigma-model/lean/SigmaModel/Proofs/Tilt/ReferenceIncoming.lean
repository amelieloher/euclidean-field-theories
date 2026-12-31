module

public import SigmaModel.Statements.Tilt.FailRuns

/-!
# The incoming history bounds of the reference chain (P2:L1968–1980)
The chain input of `Cal` contains the history hypotheses of every stage with the constants of
the rules, so `TiltReferenceIncoming` needs no smallness.
-/

@[expose] public section

open SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel

theorem tiltReferenceIncoming : TiltReferenceIncoming.Stmt := by
  intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨2, le_rfl, fun L _ _ core _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, fun τ _ _ => ⟨1, one_pos,
    fun r _ _ _ _ _ _ _ _ _ s hs D E hE => fun i => ?_⟩⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, radius, h⟩ := hE.1
  let := (D.steps true i).order
  exact ((h true).2.1 i).incoming

end SigmaModel

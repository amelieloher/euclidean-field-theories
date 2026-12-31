module

public import YMFlow.M1.Defs.GaussPoly
public import YMFlow.M1.Defs.Derivs

/-!
# YMFlow.Lib.Misc.RR1

Library subject `Misc`: a shared declaration,
copied here unchanged except for its namespace. Source:

- `YMFlow.M456.Proofs.CgmMatrix.RPart` (`atLink_expand`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow

variable {N : ℕ}

theorem atLink_expand {L : ℕ+} (e : Link (Torus L)) (X : Lie N) :
    (atLink e X : Field (Torus L) (Lie N)) =
      ∑ a, inner ℝ (lieBasis N a) X • (atLink e (lieBasis N a) : Field (Torus L) (Lie N)) := by
  have hX : X = ∑ a, inner ℝ (lieBasis N a) X • lieBasis N a := ((lieBasis N).sum_repr' X).symm
  funext f
  by_cases h : f = e
  · subst h
    simpa [atLink, Finset.sum_apply] using hX
  · simp [atLink, Finset.sum_apply, h]

end YMFlow.Lib.Misc

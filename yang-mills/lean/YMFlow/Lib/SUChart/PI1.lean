module

public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart05

/-!
# The colour tensor `𝔠` and the bracket (from l.vertex)

From the proof of l.vertex (M3, `YMFlow.M3.Proofs.Vertex`, file `FlatW.lean`), used also for l.annulus,
moved unchanged except for the namespace and the library names of what they use:
`⟨Y,[Y',Z]⟩ = 𝔠(Z,Y,Y')` (`inner_br_cycl`) and `𝔠(Z,Y',Y) = -𝔠(Z,Y,Y')` (`cfrak_swap`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

theorem inner_br_cycl (Y Y' Z : Lie N) : inner ℝ Y (br Y' Z) = cfrak Z Y Y' := by
  have h : br Y' Y = -br Y Y' := lie_ext (by rw [br_mat, lie_mat_neg, br_mat, neg_sub])
  rw [inner_br, h, inner_neg_left, neg_neg, real_inner_comm, cfrak, adLie_eq]

theorem cfrak_swap (Z Y Y' : Lie N) : cfrak Z Y' Y = -cfrak Z Y Y' := by
  have h : br Y' Y = -br Y Y' := lie_ext (by rw [br_mat, lie_mat_neg, br_mat, neg_sub])
  rw [cfrak, cfrak, adLie_eq, adLie_eq, h, inner_neg_right]

end YMFlow.Lib.SUChart

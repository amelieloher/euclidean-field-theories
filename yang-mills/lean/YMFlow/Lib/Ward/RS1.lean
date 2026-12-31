module

public import YMFlow.Lib.Taylor.Taylor22

/-!
# YMFlow.Lib.Ward.RS1

Library subject `Ward`: a declaration used by other proofs and the proof declaration
it needs, copied here unchanged except for their names. Source:

- `YMFlow.M3.Proofs.Ward.JW` (`linksAt_compl`, `transDA_zero`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow

variable {N : ℕ}

theorem linksAt_compl (k : Link ℤ) : ∃ x, k ∉ YMFlow.Lib.Misc.sL x := by
  refine ⟨k.1 - unit k.2, fun h => ?_⟩
  have h1 : ∀ z : ℤ, z ≠ z - 1 := fun z => by omega
  have h2 : ∀ z : ℤ, z + 1 ≠ z - 1 := fun z => by omega
  rcases YMFlow.Lib.Misc.mem_Sx_iff.1 h with q | q
  · have := congrFun q k.2
    simp only [Pi.sub_apply, YMFlow.Lib.Misc.unit_apply_self] at this
    exact h1 _ this
  · have := congrFun q k.2
    simp only [Link.tgt, Pi.add_apply, Pi.sub_apply, YMFlow.Lib.Misc.unit_apply_self] at this
    exact h2 _ this

theorem transDA_zero (X : Lie N) (t : ℝ) (A : Field ℤ (Lie N)) (k : Link ℤ) : transDA X t A 0 k = 0 := by
  obtain ⟨x, hx⟩ := linksAt_compl k
  have : (0 : Pt ℤ → Lie N) = Pi.single x 0 := (Pi.single_zero x).symm
  rw [this]
  exact YMFlow.Lib.Taylor.transDA_off X t 0 A hx

end YMFlow.Lib.Ward

module

public import SigmaModel.Defs.Moves.Match

/-! Patch lifts for one spin per block and no observations (P2:L2459–2463, L5821–5823). -/

public section

namespace SigmaModel.Compact.RulePatchMap

/-- When the fine spins are the blocks and both observation types are empty, the block match
itself gives the fine correspondence. -/
def ofNoObservations {R R' : ℕ} [NeZero R] [NeZero R'] {Y Y' : Type*}
    [IsEmpty Y] [IsEmpty Y'] (obs : Y → Site R R) (obs' : Y' → Site R' R')
    {A : Finset (Site R R)} {A' : Finset (Site R' R')} {s : ℕ} (m : Match A A' s) :
    RulePatchMap id obs id obs' m where
  fine := m.equiv
  observation := Equiv.equivOfIsEmpty _ _
  fine_block _ := rfl
  obs_block y := (IsEmpty.false y).elim

end SigmaModel.Compact.RulePatchMap

module

public import SigmaModel.Defs.Compact.Allocation
public import SigmaModel.Defs.Compact.Law

/-!
# x.tilt.translates (P2:L5565–5569)
Translation of the test labels of one observation step by a block of the coarse grid, and the
block translation which belongs to an anchor. On the reference grid the fine side is `L` times
the coarse side, so the fine sites move by `L` times the block.
-/

@[expose] public section

open SigmaModel.Compact

namespace SigmaModel.Tilt

/-- The fine translation which lies over the block translation `a`. -/
def fineShift (g : Grid) (a : g.Y) (x : g.X) : g.X :=
  (x.1 + ((g.L*a.1.val : ℕ) : ZMod g.fine), x.2 + ((g.L*a.2.val : ℕ) : ZMod g.fine))

/-- The translate of a test label by the block `a`. Every type keeps its type. -/
def labelShift (g : Grid) (a : g.Y) : g.TestLabel → g.TestLabel
  | .inl (.inl e) => .inl (.inl (fineShift g a e.1, e.2))
  | .inl (.inr Y) => .inl (.inr (Y+a))
  | .inr (.inl (.inl e)) => .inr (.inl (.inl (e.1+a, e.2)))
  | .inr (.inl (.inr (.inl e))) => .inr (.inl (.inr (.inl (e.1+a, e.2))))
  | .inr (.inl (.inr (.inr x))) => .inr (.inl (.inr (.inr (fineShift g a x))))
  | .inr (.inr (.inl Y)) => .inr (.inr (.inl (Y+a)))
  | .inr (.inr (.inr x)) => .inr (.inr (.inr (fineShift g a x)))

/-- The block `L^j x` of the coarse grid of step `i`, where `j = J-i-1` is the reversed level of
that grid and `x` is a site of the terminal grid (P2:L5543–5544). -/
noncomputable def anchorShift {s : Schedule} (hs : s.Valid) (i : Fin s.J)
    (x : s.LevelSite true (Fin.last s.J)) : (s.grid hs true i).Y :=
  (((s.L^(s.J-(i.val+1)) * x.1.val : ℕ) : ZMod (s.grid hs true i).coarse),
   ((s.L^(s.J-(i.val+1)) * x.2.val : ℕ) : ZMod (s.grid hs true i).coarse))

end SigmaModel.Tilt

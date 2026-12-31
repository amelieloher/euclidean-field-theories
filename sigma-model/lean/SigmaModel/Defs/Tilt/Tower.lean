module

public import SigmaModel.Defs.Cal.Transitions
public import SigmaModel.Defs.Tilt.Profile

/-!
# x.tilt.windows (P2:L5759–5764)
The windows visited from a terminal window: the window of the last cutoff, then the input
windows of the forward steps, from the terminal level towards the fine levels. The enlargement
at the step from depth `k+1` to depth `k` is `2 rad k`, at the cutoff `2 radT`.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

namespace SigmaModel.Tilt

noncomputable section

/-- The radius, on the terminal grid, of the window at depth `k`. -/
def towerRadius (u radT : ℕ) (rad : ℕ → ℕ) (k : ℕ) : ℕ :=
  u + 2*radT + ∑ d ∈ Finset.range k, 2*rad d

/-- The window of the centre `x` at the forward level `i`. -/
def windowTower {s : Schedule} (hs : s.Valid) (u radT : ℕ) (rad : ℕ → ℕ)
    (x : s.LevelSite true (Fin.last s.J)) :
    (i : Fin (s.J+1)) → Finset (s.LevelSite true i) :=
  letI := s.levelNeZero hs true (Fin.last s.J)
  Fin.reverseInduction (motive := fun i => Finset (s.LevelSite true i))
    ((Transition.terminal (s := s) false).inputWindow hs true
      (Compact.neighbourhood (R := s.sideAt true (Fin.last s.J : Fin (s.J+1))) {x} u) (2*radT))
    (fun i A => (Transition.forward i).inputWindow hs true A (2*rad (s.J-(i.val+1))))

end

end SigmaModel.Tilt

module

public import SigmaModel.Defs.Compact.Moves

/-! Observation locality for `TiltChord`, P2:L5605. -/

public section

namespace SigmaModel.TiltChord

open Compact

/-- A word fixes an observation if each marked attempt fixes it at every state. -/
theorem observation_eq_of_no_failed_move {X Y B J : Type*} [DecidableEq B]
    {block : X → B} {obsBlock : Y → B} {n : ℕ}
    {rules : J → MoveRule X Y B block obsBlock n} (l : List (Attempt rules)) (y : Y)
    (h : ∀ a ∈ l, a.2.isSome = true →
      ∀ r mark, ((rules a.1).map mark r).2 y = r.2 y)
    (r : Config X n × Config Y n) :
    (runState r l).2 y = r.2 y := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change (runState (attemptMap a r) l).2 y = r.2 y
    rw [ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    obtain ⟨j, _ | mark⟩ := a
    · rfl
    · exact h ⟨j, some mark⟩ List.mem_cons_self rfl r mark

end SigmaModel.TiltChord

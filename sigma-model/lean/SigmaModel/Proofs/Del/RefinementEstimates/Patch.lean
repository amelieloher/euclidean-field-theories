module

public import SigmaModel.Statements.Del.RefinementPieces
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: extend a tracked patch
Reflect a square to extend its chord bound over the torus. This permits direct use of
minimum locality in the sample comparison at P2:L4467–4474.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del

private def foldInterval (r t : ℕ) : ℕ :=
  if t ≤ 2*r then t else 4*r-t

private theorem foldInterval_le (r t : ℕ) : foldInterval r t ≤ 2*r := by
  unfold foldInterval
  split <;> omega

private theorem foldInterval_succ (r t : ℕ) :
    foldInterval r (t+1) = foldInterval r t ∨
    foldInterval r (t+1) = foldInterval r t+1 ∨
    foldInterval r t = foldInterval r (t+1)+1 := by
  unfold foldInterval
  split <;> split <;> omega

private def foldAxis {R : ℕ} (o : ZMod R) (r : ℕ) (x : ZMod R) : ZMod R :=
  o-r+foldInterval r (x-(o-r)).val

private theorem foldAxis_range {R : ℕ} (o : ZMod R) (r : ℕ) (x : ZMod R) :
    ∃ j < 2*r+1, foldAxis o r x = o-r+j :=
  ⟨_, by have := foldInterval_le r (x-(o-r)).val; omega, rfl⟩

private theorem foldAxis_eq {R : ℕ} [NeZero R] {o x : ZMod R} {r : ℕ}
    (hR : 4*r+1 ≤ R) (hx : ∃ j < 2*r+1, x = o-r+j) : foldAxis o r x = x := by
  obtain ⟨j, hj, rfl⟩ := hx
  unfold foldAxis
  rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega), foldInterval,
    ite_eq_left (show j ≤ 2*r by omega)]

private theorem foldAxis_adjacent {R : ℕ} [NeZero R] {r : ℕ} (hR : 4*r+1 ≤ R)
    (o x : ZMod R) :
    foldAxis o r (x+1) = foldAxis o r x ∨
    foldAxis o r (x+1) = foldAxis o r x+1 ∨
    foldAxis o r x = foldAxis o r (x+1)+1 := by
  let t := x-(o-r)
  have hnext : x+1-(o-r) = t+1 := by dsimp [t]; abel
  have hval : ((t.val : ℕ) : ZMod R) = t := ZMod.natCast_zmod_val t
  by_cases he : t.val+1 < R
  · have hcast : (t+1).val = t.val+1 := by
      conv_lhs => rw [← hval, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt he]
    unfold foldAxis
    rw [hnext, hcast]
    rcases foldInterval_succ r t.val with h | h | h
    · left
      simpa only [t] using congrArg (fun k : ℕ => o-(r : ZMod R)+k) h
    · right; left
      simp [show (x-(o-r)).val = t.val from rfl, h, Nat.cast_add, add_assoc]
    · right; right
      change o-r+(foldInterval r t.val : ZMod R) =
        o-r+(foldInterval r (t.val+1) : ZMod R)+1
      rw [h, Nat.cast_add, Nat.cast_one, add_assoc]
  · have ht : t.val+1 = R := by have := ZMod.val_lt t; omega
    have hk : t+1 = 0 := by
      rw [← hval, ← Nat.cast_one, ← Nat.cast_add, ht, ZMod.natCast_self]
    left
    have hf : foldInterval r t.val = 0 := by
      unfold foldInterval
      split <;> omega
    rw [foldAxis, foldAxis, hnext, hk]
    change o-r+(foldInterval r (0 : ZMod R).val : ZMod R) = o-r+(foldInterval r t.val : ZMod R)
    rw [ZMod.val_zero, hf]
    simp [foldInterval]

/-- Reflect a square, with enough room on the torus to return to its first edge.
The extension agrees on the square and inherits its chord bound. -/
theorem exists_chord_extension {R n : ℕ} [NeZero R] {r : ℕ} (hR : 4*r+1 ≤ R)
    (o : Site R R) (q : Config (Site R R) n) {d : ℝ} (hd : 0 ≤ d)
    (hq : ∀ e : Bond R, e.1 ∈ ball o r → chord q e ≤ d) :
    ∃ Q : Config (Site R R) n, (∀ x ∈ ball o r, Q x = q x) ∧
      ∀ e : Bond R, chord Q e ≤ d := by
  let F : Site R R → Site R R := fun x => (foldAxis o.1 r x.1, foldAxis o.2 r x.2)
  have hF (x : Site R R) : F x ∈ ball o r :=
    DelPairedReverse.mem_ball_iff.mpr ⟨foldAxis_range _ _ _, foldAxis_range _ _ _⟩
  refine ⟨q ∘ F, ?_, ?_⟩
  · intro x hx
    have h := DelPairedReverse.mem_ball_iff.mp hx
    exact congrArg q (Prod.ext (foldAxis_eq hR h.1) (foldAxis_eq hR h.2))
  · rintro ⟨x, i⟩
    have hstep : F (x + step R R i) = F x ∨
        F (x + step R R i) = F x + step R R i ∨
        F x = F (x + step R R i) + step R R i := by
      fin_cases i
      · rcases foldAxis_adjacent hR o.1 x.1 with h | h | h
        · left; exact Prod.ext h (by simp [F, step])
        · right; left; exact Prod.ext h (by simp [F, step])
        · right; right; exact Prod.ext h (by simp [F, step])
      · rcases foldAxis_adjacent hR o.2 x.2 with h | h | h
        · left; exact Prod.ext (by simp [F, step]) h
        · right; left; exact Prod.ext (by simp [F, step]) h
        · right; right; exact Prod.ext (by simp [F, step]) h
    change ‖(q (F x) : Amb n)-q (F (x+step R R i))‖ ≤ d
    rcases hstep with h | h | h
    · simpa [h] using hd
    · rw [h]
      exact hq (F x,i) (hF x)
    · rw [norm_sub_rev, h]
      exact hq (F (x+step R R i),i) (hF _)

end SigmaModel.DelRefinementEstimates

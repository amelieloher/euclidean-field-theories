module

public import SigmaModel.Defs.Cal.Reference
public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Proofs.Hist.TerminalData.Tests

/-!
# The closed support of a level, for the reverse support statements, P2:L4654

Positivity of the compact weight and of the input weight of a step in terms of the cutoffs, and the
energy bound on the closed support of the compact law.
-/

public section

namespace SigmaModel.CalReverseSupport

open Compact Stiff Cal Hist

theorem compactWeight_pos {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) {q : Config (Site R R) n} (hq : q ∈ chart t.τ)
    (hχ : ∀ x, t.χ q x ≠ 0) : 0 < compactWeight t b U q := by
  unfold compactWeight
  rw [ite_eq_left hq]
  exact mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun x _ => (t.cut.bounds _).1.lt_of_ne' (hχ x))

/-- A state of positive input weight is in the chart and no cutoff vanishes there. -/
theorem of_inWeight_pos {X Y B J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [DecidableEq B] {n : ℕ} (d : StepData X Y B J n) {z : State X Y n}
    (h : 0 < d.inWeight z) : z ∈ d.chart ∧ ∀ w, d.cutoff w z ≠ 0 := by
  unfold StepData.inWeight at h
  split at h
  · next hz =>
    refine ⟨hz, fun w hw => ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ w) hw, mul_zero] at h
    exact lt_irrefl _ h
  · exact (lt_irrefl _ h).elim

/-- On the closed support of a level the cutoff energy is at most three times the threshold. -/
theorem ecut_le_of_mem_levelSupport {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {ref : Bool} {t : Tests} (i : Fin (s.J+1))
    (hg : letI := s.levelNeZero hs ref i
      CutoffGuards (R := s.sideAt ref i) (n := s.n) t) {V : Level s ref i}
    (hV : V ∈ levelSupport D t ref i) :
    letI := s.levelNeZero hs ref i
    Ecut t.rate V ≤ 3*t.T := by
  let := s.levelNeZero hs ref i
  apply closure_minimal ?_ (HistoryTerminalData.isClosed_Ecut_le t.rate (3*t.T)) hV
  intro q hq
  apply HistoryTerminalData.Ecut_le_of_chi_ne hg
  intro x hx
  change 0 < compactWeight t (D.b i.val) ((D.laws ref).U i) q at hq
  unfold compactWeight at hq
  split at hq
  · rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, mul_zero] at hq
    exact lt_irrefl _ hq
  · exact lt_irrefl _ hq

end SigmaModel.CalReverseSupport

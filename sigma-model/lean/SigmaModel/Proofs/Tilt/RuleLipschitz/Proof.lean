module

public import SigmaModel.Proofs.Tilt.RuleLipschitz.Step
public import SigmaModel.Statements.Tilt.Shared

/-!
# `TiltRuleLipschitz` (P2:L5668–5669, L5681–5692)

Each block incurs a factor only when the word performs a move on that block.
-/

public section

open SigmaModel.Compact SigmaModel.Hist
open SigmaModel.HistoryInverseSupport (map_join_of_not_mem runState_cons)

namespace SigmaModel
namespace TiltRuleLipschitz

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

private theorem attempt_chord (hn : 3 ≤ n)
    (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (a : Attempt d.rules) (o : Site R R) (r r' : State X Y n) :
    chordSum d {o} (attemptMap a r) (attemptMap a r') ≤
      (if touches o a then 2 * C * C else 1) * chordSum d {o} r r' := by
  rcases a with ⟨j, _ | mark⟩
  · simp [touches, failureAt, attemptMap]
  · by_cases hm : o ∈ (d.rules j).moving
    · simpa [touches, failureAt, attemptMap, hm] using mark_chord hn h hs j mark o r r'
    · have hfix : chordSum d {o} ((d.rules j).map mark r) ((d.rules j).map mark r') =
          chordSum d {o} r r' := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hz' : d.blockOf z = o := by simpa using hz
        have hzm : d.blockOf z ∉ (d.rules j).moving := hz'.symm ▸ hm
        rw [map_join_of_not_mem (h.locality j) mark r z hzm,
          map_join_of_not_mem (h.locality j) mark r' z hzm]
      simpa [touches, failureAt, attemptMap, hm] using hfix.le

private theorem run_chord_count (hn : 3 ≤ n)
    (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (o : Site R R) (word : List (Attempt d.rules)) (r r' : State X Y n) :
    chordSum d {o} (runState r word) (runState r' word) ≤
      (2 * C * C) ^ (word.filter (touches o)).length * chordSum d {o} r r' := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  induction word generalizing r r' with
  | nil => simp [runState]
  | cons a word ih =>
    rw [runState_cons, runState_cons]
    calc
      _ ≤ (2 * C * C) ^ (word.filter (touches o)).length *
            chordSum d {o} (attemptMap a r) (attemptMap a r') :=
        ih _ _
      _ ≤ (2 * C * C) ^ (word.filter (touches o)).length *
            ((if touches o a then 2 * C * C else 1) * chordSum d {o} r r') :=
        mul_le_mul_of_nonneg_left (attempt_chord hn h hs a o r r') (by positivity)
      _ = _ := by by_cases ha : touches o a <;> simp [ha, pow_succ, mul_assoc]

end TiltRuleLipschitz

open TiltRuleLipschitz in
theorem TiltRuleLipschitz.proof : TiltRuleLipschitz.Stmt := by
  intro n hn C P c₀ cPath hC _ _
  let B : ℝ := 2 * C * C
  let C' : ℝ := max (2 * C) (B ^ ⌊C⌋₊)
  have hB : 1 ≤ B := by
    have h2C : 1 ≤ 2 * C := by linarith
    exact h2C.trans (le_mul_of_one_le_right (by positivity) hC)
  refine ⟨C', (show 1 ≤ 2 * C by linarith).trans (le_max_left _ _), ?_⟩
  intro R _ _ X Y J _ _ _ _ _ _ d h hs
  constructor
  · intro j r r'
    have hw := weights hn h hs j r r'
    have hscale : (2 * C) * d.b ^ P * chordSum d (d.rules j).patch r r' ≤
        C' * d.b ^ P * chordSum d (d.rules j).patch r r' :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg (zero_le_one.trans h.positive.2.1) _))
        (Finset.sum_nonneg fun _ _ => dist_nonneg)
    exact ⟨hw.1.trans hscale, fun mark => (hw.2 mark).trans hscale⟩
  · intro r hr word hw r' o
    have hcount : (word.filter (touches o)).length ≤ ⌊C⌋₊ :=
      Nat.le_floor ((h.runCount r hr word hw).2 o)
    refine (run_chord_count hn h hs o word r r').trans ?_
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hB hcount).trans (le_max_right _ _))
      (Finset.sum_nonneg fun _ _ => dist_nonneg)

end SigmaModel

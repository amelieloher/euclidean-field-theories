module

public import SigmaModel.Defs.Tilt.BlockPaths
public import SigmaModel.Proofs.Tilt.PathSumAssembly.Anchor

/-!
# The linear chord recurrence for TiltIntermediate (P2:L5584–5587, P2:L5592, P2:L5661)
A failed label touching the output site is charged the diameter of the sphere.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- Some failed test of the step has the output site in its patch. -/
@[expose] def touchesFailure (D : Chain s hs) (l : Fin s.J) (y : s.LevelSite true l.succ) :
    Set (DescentSample D) :=
  letI := (D.steps true l).order
  let d := (D.steps true l).data
  {ω | ∃ j ∈ drawFailures d (ω.2 l), y ∈ (d.rules j).patch}

/-- Drop the component terms of the replay recurrence and charge a bounded additive error
where a patch of a failed label touches the output. -/
theorem linear_recurrence {φ : ℝ → ℝ} {C : ℝ} {P : ℕ} {ω : DescentSample D} {l : Fin s.J}
    (hrec : Recurrence φ C P ω l) (y : s.LevelSite true l.succ) :
    chordAt ω l.succ y ≤
      ENNReal.ofReal (Real.sqrt (gain (s.grid hs true l) φ (ω.1 l.castSucc).1 y *
        gain (s.grid hs true l) φ (ω.1 l.castSucc).2 y)) *
        (∑ x ∈ (s.grid hs true l).block y,
          ENNReal.ofReal ((s.grid hs true l).Q φ y x) * chordAt ω l.castSucc x) +
        (touchesFailure D l y).indicator (fun _ => 2) ω := by
  classical
  by_cases h : ω ∈ touchesFailure D l y
  · rw [Set.indicator_of_mem h]
    exact (PathSumAsm.chordAt_le_two _ _ _).trans le_add_self
  · let := (D.steps true l).order
    let d := (D.steps true l).data
    have hnone (A) (hA : A ∈ connectedTouching d y) : ¬ A ⊆ drawFailures d (ω.2 l) := by
      simp only [connectedTouching, Finset.mem_filter] at hA
      obtain ⟨_, _, j, hj, hy⟩ := hA
      exact fun hsub => h ⟨j, hsub hj, hy⟩
    rw [Set.indicator_of_notMem h, add_zero]
    have hh := hrec y
    have hzero : (∑ A ∈ connectedTouching d y,
        if A ⊆ drawFailures d (ω.2 l) then
          ENNReal.ofReal (C^A.card*d.b^P) * (ω.2 l).2 A *
            ∑ x ∈ componentChildren d A, chordAt ω l.castSucc x
        else 0) = 0 := Finset.sum_eq_zero fun A hA => ite_eq_right (hnone A hA)
    change _ ≤ _ + _ at hh
    rw [hzero, add_zero] at hh
    refine hh.trans (le_of_eq (congrArg (_ * ·) ?_))
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hxy : (s.grid hs true l).index x ≠ y := fun he =>
      hx (by simpa only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and] using he)
    simp [Grid.Q, Grid.raw, hxy]

end SigmaModel.TiltIntermediate

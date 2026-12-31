module

public import SigmaModel.Proofs.Step.WindowTail.Coefficients
public import SigmaModel.Proofs.Step.WindowTail.Geometry

/-! Buffered Wick carrier for the retained-window estimate, L2040–L2055.
The geometric argument is adapted from this repository's
SigmaModel.Proofs.Step.WindowTail.Proof. -/

public section

namespace SigmaModel.WindowRetained

open Classical FormalBoundsEstimates StepEvaluation WindowTail

theorem retained_window_buffer {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepData) (D : BulkPart 𝕜 n) (h : X.g.IsLawful) (hM : (2 : ℝ) ≤ X.M')
    (Y : Lattice) :
    WindowBuffer (X.shortIn n) Y ((X.M' : ℝ) / 2)
      ((X.onPlane D).windowLegs (lowMomentWindow X Y)) (lowMomentWindow X Y) := by
  refine ⟨by positivity, ?_⟩
  intro Z hz
  change Periods.plane.dist Y Z ≤ (X.M' : ℝ) / 2 at hz
  have hz' : Periods.plane.dist Y Z ≤ (X.M' : ℝ) := by linarith
  refine ⟨near_mem_window X hz', ?_⟩
  intro a ha
  cases a with
  | pole => exact (ha (by simp [StepOn.windowLegs])).elim
  | out z =>
    have hnot : z ∉ lowMomentWindow X Y := fun hm => ha (by
      simp only [StepOn.windowLegs]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))
    have hd := lt_of_not_ge ((ball_iff Y z (2 * X.M' + 1)).not.mp hnot)
    push_cast at hd
    change (X.M' : ℝ) / 2 ≤ Periods.plane.dist Z z
    linarith [Tools.dist_triangle Periods.plane Y Z z]
  | noise x =>
    have hnot : x ∉ (X.onPlane D).free (lowMomentWindow X Y) ∅ := fun hm => ha (by
      simp only [StepOn.windowLegs]
      exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)))
    exact noise_window_buffer X D h hM hz' hnot

end SigmaModel.WindowRetained

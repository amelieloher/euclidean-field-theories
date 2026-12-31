module

public import Phi44.Proofs.S1314.TorusExist.Energy
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Auxiliary facts on the torus drift: regularity and the clamp (background for `torusLangevinExists`)
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open Metric Set
open scoped NNReal

variable {L : ℕ} [NeZero L]

/-- The drift is smooth. -/
theorem drift_contDiff (m g : ℝ) : ContDiff ℝ 1 (drift L m g) := by
  refine contDiff_pi.2 fun x => ?_
  simp only [drift, torusLangevinDrift, Matrix.mulVec, dotProduct]
  fun_prop

/-- The drift is Lipschitz on every ball. -/
theorem drift_lipschitz_ball (m g ρ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (drift L m g) (closedBall (0 : TorusField L) ρ) :=
  (drift_contDiff m g).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)

/-- The drift is bounded on every ball. -/
theorem drift_bound_ball (m g ρ : ℝ) :
    ∃ B : ℝ, ∀ y ∈ closedBall (0 : TorusField L) ρ, ‖drift L m g y‖ ≤ B :=
  (isCompact_closedBall _ _).exists_bound_of_continuousOn (drift_contDiff m g).continuous.continuousOn

/-- The coordinatewise clamp to `[-R, R]`. -/
def clamp (R : ℝ) (y : TorusField L) : TorusField L := fun x => max (-R) (min R (y x))

theorem norm_clamp_le {R : ℝ} (hR : 0 ≤ R) (y : TorusField L) : ‖clamp R y‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun x => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [NeZero L] in
theorem clamp_of_le {R : ℝ} {y : TorusField L} (h : ∀ x, |y x| ≤ R) : clamp R y = y := by
  funext x
  have := abs_le.1 (h x)
  simp [clamp, min_eq_right this.2, max_eq_right this.1]

theorem clamp_lipschitz (R : ℝ) : LipschitzWith 1 (clamp (L := L) R) := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro x
  have h : ∀ p q : ℝ, |max (-R) (min R p) - max (-R) (min R q)| ≤ |p - q| := by
    intro p q
    have e1 : |min R p - min R q| ≤ |p - q| := by
      have := abs_min_sub_min_le_max R p R q
      refine this.trans ?_
      simp
    calc |max (-R) (min R p) - max (-R) (min R q)| ≤ |min R p - min R q| := by
          have := abs_max_sub_max_le_abs (min R p) (min R q) (-R)
          rwa [max_comm (min R p), max_comm (min R q)] at this
      _ ≤ |p - q| := e1
  have h1 := h (y x) (y' x)
  have h2 := dist_le_pi_dist y y' x
  rw [Real.dist_eq] at h2
  simpa [clamp, Real.dist_eq] using h1.trans h2

end Phi44.Proofs.TorusExist

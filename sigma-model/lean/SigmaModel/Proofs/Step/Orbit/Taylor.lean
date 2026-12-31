module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-! Taylor remainder bounds for the deterministic orbit (L1859–L1863). -/

public section

namespace SigmaModel.Orbit

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem segment_iterated_bound {j : ℕ} {f : E → F} {z : E} {C : ℝ}
    (hs : ∀ y ∈ segment ℝ 0 z, ContDiffAt ℝ (j + 1 : ℕ) f y)
    (hb : ∀ y ∈ segment ℝ 0 z, ‖iteratedFDeriv ℝ (j + 1) f y‖ ≤ C)
    (hz : iteratedFDeriv ℝ j f 0 = 0) :
    ‖iteratedFDeriv ℝ j f z‖ ≤ C * ‖z‖ := by
  have hd (y : E) (hy : y ∈ segment ℝ 0 z) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ j f) y :=
    (hs y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  have hderiv (y : E) (hy : y ∈ segment ℝ 0 z) :
      ‖fderiv ℝ (iteratedFDeriv ℝ j f) y‖ ≤ C := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hb y hy
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hd hderiv
    (convex_segment (𝕜 := ℝ) (0 : E) z) (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  simpa only [hz, sub_zero] using hmv

/-- A function whose derivatives below order `r` vanish at zero has weighted
derivative bounds on every segment in the domain from zero. -/
theorem vanishing_jet_bound {r : ℕ} {f : E → F} {S : Set E} {B : ℝ}
    (hS : ∀ z ∈ S, segment ℝ 0 z ⊆ S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ r f z)
    (hB : 0 ≤ B) (hb : ∀ z ∈ S, ‖iteratedFDeriv ℝ r f z‖ ≤ B)
    (hzero : ∀ j < r, iteratedFDeriv ℝ j f 0 = 0) :
    ∀ j ≤ r, ∀ z ∈ S, ‖iteratedFDeriv ℝ j f z‖ ≤ B * ‖z‖ ^ (r - j) := by
  have h (k : ℕ) : k ≤ r → ∀ z ∈ S, ‖iteratedFDeriv ℝ (r - k) f z‖ ≤ B * ‖z‖ ^ k := by
    induction k with
    | zero =>
      intro _ z hz
      simpa using hb z hz
    | succ k ih =>
      intro hk z hz
      have hj : r - (k + 1) < r := by omega
      let j := r - (k + 1)
      have hnorm (y : E) (hy : y ∈ segment ℝ 0 z) : ‖y‖ ≤ ‖z‖ := by
        have hy' := (convex_closedBall (0 : E) ‖z‖).segment_subset
          (show (0 : E) ∈ Metric.closedBall 0 ‖z‖ by simp)
          (show z ∈ Metric.closedBall 0 ‖z‖ by simp) hy
        simpa only [Metric.mem_closedBall, dist_zero_right] using hy'
      have hderiv (y : E) (hy : y ∈ segment ℝ 0 z) :
          ‖iteratedFDeriv ℝ (j + 1) f y‖ ≤ B * ‖z‖ ^ k := by
        rw [show j + 1 = r - k by dsimp [j]; omega]
        exact (ih (by omega) y (hS z hz hy)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) (hnorm y hy) k) hB)
      have hmv := segment_iterated_bound (f := f) (j := j) (z := z)
        (fun y hy => (hf y (hS z hz hy)).of_le (by exact_mod_cast (show j + 1 ≤ r by omega)))
        hderiv (hzero j hj)
      rw [mul_assoc, ← pow_succ] at hmv
      exact hmv
  intro j hj z hz
  have hh := h (r - j) (by omega) z hz
  have he : r - (r - j) = j := by omega
  rwa [he] at hh

end SigmaModel.Orbit

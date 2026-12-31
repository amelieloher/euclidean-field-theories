module

public import SigmaModel.Proofs.Del.SmoothIncrement.Riemann
public import SigmaModel.Proofs.Del.SmoothIncrement.Smooth
public import SigmaModel.Proofs.Geom.Sampling.Grid
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Sampling the continuum energy difference for DelSmoothIncrement
P2:L4486–4488 and P2:L4507. The density difference vanishes on the open exterior.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open MeasureTheory Sampling Set

private theorem density_continuousOn {v : JoinContField} {R : ℝ}
    (hv : JoinContRegular R v) : ContinuousOn (insertionEnergyDensity v) (joinContRegion R) := by
  have hs : IsOpen (joinContRegion R) := Metric.isOpen_ball
  have hd := hv.1.continuousOn_fderiv_of_isOpen hs (by norm_num)
  unfold insertionEnergyDensity
  exact (continuousOn_finsetSum _ (fun i _ =>
    (hd.clm_apply continuousOn_const).norm.pow 2)).div_const 2

theorem density_increment_riemann {r h B θ : ℝ}
    (hr : 1 ≤ r) (hh : 0 < h) (hh1 : h ≤ 1) (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    {v w : JoinContField} (hv : JoinContRegular (200 * (r + 10)) v)
    (hw : JoinContRegular (200 * (r + 10)) w) (he : EqOn v w (joinContDisk r)ᶜ)
    (hb : ∀ x ∈ joinContRegion (200 * (r + 10)),
      ‖fderiv ℝ v x‖ ≤ B ∧ ‖fderiv ℝ w x‖ ≤ B)
    (hm : ∀ x ∈ joinContRegion (200 * (r + 10)), ∀ y ∈ joinContRegion (200 * (r + 10)),
      ‖x - y‖ ≤ 2 * h →
        ‖fderiv ℝ v x - fderiv ℝ v y‖ + ‖fderiv ℝ w x - fderiv ℝ w y‖ ≤ θ) :
    |h ^ 2 * (∑' z : Bg.Lattice, (insertionEnergyDensity w (h • latticeVector z) -
        insertionEnergyDensity v (h • latticeVector z))) -
        (joinContEnergy w (joinContDisk (2 * r + 6)) -
          joinContEnergy v (joinContDisk (2 * r + 6)))| ≤ (2 * r + 7 * h) ^ 2 * (4 * B * θ) := by
  let f (x : E2) := insertionEnergyDensity w x - insertionEnergyDensity v x
  have hzero (x : E2) (hx : r < ‖x‖) : f x = 0 := by
    unfold f insertionEnergyDensity
    rw [fderiv_eq_of_agreesOutsideDisk he hx, sub_self]
  have hs : IsOpen (joinContRegion (200 * (r + 10))) := Metric.isOpen_ball
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : r < ‖x‖
    · apply (continuousAt_const : ContinuousAt (fun _ : E2 => (0 : ℝ)) x).congr
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact (hzero y hy).symm
    · have hxs : x ∈ joinContRegion (200 * (r + 10)) := by
        simp [joinContRegion]
        linarith
      exact ((density_continuousOn hw).sub (density_continuousOn hv) x hxs).continuousAt
        (hs.mem_nhds hxs)
  have hosc (x y : E2) (hd : ‖x - y‖ ≤ 2 * h) : |f x - f y| ≤ 4 * B * θ := by
    by_cases hout : r < ‖x‖ ∧ r < ‖y‖
    · rw [hzero _ hout.1, hzero _ hout.2, sub_self, abs_zero]
      positivity
    · have hab := abs_le.mp (abs_norm_sub_norm_le x y)
      have hxy : ‖x‖ ≤ r + 2 * h ∧ ‖y‖ ≤ r + 2 * h := by
        push Not at hout
        by_cases hx : r < ‖x‖
        · have hy := hout hx
          constructor <;> linarith [hab.2]
        · constructor <;> linarith [hab.1]
      have hx : x ∈ joinContRegion (200 * (r + 10)) := by
        simp [joinContRegion]
        linarith [hxy.1]
      have hy : y ∈ joinContRegion (200 * (r + 10)) := by
        simp [joinContRegion]
        linarith [hxy.2]
      have hv' := density_oscillation (hb x hx).1 (hb y hy).1
        (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hm x hx y hy hd))
      have hw' := density_oscillation (hb x hx).2 (hb y hy).2
        (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hm x hx y hy hd))
      dsimp [f]
      rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (by linarith)
  let S := joinContDisk (2 * r + 6)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hsub : S ⊆ joinContRegion (200 * (r + 10)) := by
    intro x hx
    simp only [S, joinContDisk, joinContRegion, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right] at *
    linarith
  have hi : (∫ x, f x) = joinContEnergy w S - joinContEnergy v S := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx => by
      apply hzero
      have hx' : 2 * r + 6 < ‖x‖ := by simpa [S, joinContDisk] using hx
      linarith)]
    exact integral_sub
      ((density_continuousOn hw).mono hsub |>.integrableOn_compact hS)
      ((density_continuousOn hv).mono hsub |>.integrableOn_compact hS)
  simpa only [f, latticeVector, hi] using
    grid_riemann_oscillation f hf hh (by linarith : 0 ≤ r) (by positivity) hzero hosc

end SigmaModel.DelSmoothIncrement

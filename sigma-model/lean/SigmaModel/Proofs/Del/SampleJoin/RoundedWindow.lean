module

public import SigmaModel.Proofs.Del.SampleJoin.JumpWindow
public import SigmaModel.Proofs.Del.InsertionGeometry.Proof

/-!
# Geometry of the rounded lattice face for DelSampleJoin

The rounded face has the whole shrinking readout window within the
continuum flat disk. Its prescribed test square and base site fit inside
that window, P2:L4509–4515.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

variable {R : ℕ} [NeZero R]

theorem rounded_window_exists {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {frame : Sph 3 → Sph 3} (hframe : Del.IsFrame frame)
    {D D' s t r h : ℝ} (hD : 1 ≤ D) (hDD : 10000 * (D + 1) ≤ D') (hs : 4 ≤ s)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hr : 1 ≤ r) (hst : s ≤ t / h)
    (hside : 100000 * (r + 5) / h < R) {o : Site R R} {z : E2}
    (hdisc : Metric.closedBall z (3 * D' * t) ⊆ Metric.ball 0 r) :
    ∃ p : Site R R, ‖facePoint h o p - z‖ ≤ h ∧
      let F := ball p (Nat.ceil (100 * (2 * D + 12) * (t / h)))
      (∀ x ∈ F, nodePoint h o x ∈ Metric.closedBall z (3 * D' * t)) ∧
      F ⊆ sampleSupport o r h ∧ p ∈ F ∧ testSquare D s p ⊆ F ∧
      baseSite D s p ∈ testSquare D s p ∧
      (∀ x ∉ F, 2 * (D * (t / h)) ≤ ‖faceOffset p x‖) ∧
      100000 * (2 * D + 7) * (t / h) < R := by
  have hD' : 0 < D' := by linarith
  have htt : h ≤ t := by
    have ht := (le_div_iff₀ hh).mp hst
    nlinarith only [ht, hs, mul_nonneg (sub_nonneg.mpr hs) hh.le, hh.le]
  have ht := hh.trans_le htt
  obtain ⟨hzn, _⟩ := insertionDisk_radius (by positivity) hdisc
  have hR : 2 * (‖z‖ / h + 1) < R := by
    have hb := (div_lt_iff₀ hh).mp hside
    apply (mul_lt_mul_iff_left₀ hh).mp
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
    linarith only [hb, hzn, hh₁, hr]
  obtain ⟨p, hp⟩ := exists_facePoint_near hh o z hR
  let F := ball p (Nat.ceil (100 * (2 * D + 12) * (t / h)))
  have hF (x : Site R R) (hx : x ∈ F) :=
    (flat_window_nodes hD hDD hh htt hh₁ hr hside hp hdisc x hx).1
  have hFA : F ⊆ sampleSupport o r h := by
    intro x hx
    apply mem_ball_of_norm_nodePoint_le hh
    have hmem := hdisc (hF x hx)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    exact hmem.le
  have hpF : p ∈ F := by
    rw [show F = ball p _ from rfl, JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist]
    simp [siteMaxDist]
  have htest := flat_window_has_testSquare hD hh htt (by linarith : 0 ≤ s) hst p
  have hperiod := flat_window_period hD hDD hh htt hdisc hside (u := t / h) le_rfl
  rw [div_inv_eq_mul] at hperiod
  have hbperiod : 100000 * (D * s + 1) < R := by
    have hm := mul_le_mul_of_nonneg_left hst (zero_le_one.trans hD)
    have hS : 1 ≤ t / h := by linarith
    nlinarith only [hperiod, hm, hS, mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hS)]
  have hDs : 4 ≤ D * s := by
    nlinarith only [hs, hD, mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hs)]
  obtain ⟨hb, _⟩ := DelInsertionGeometry.proof ψ hψ frame hframe D s hD
    (by linarith : 1 ≤ s) hDs R hbperiod
  have hbase : baseSite D s p ∈ testSquare D s p := by
    simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have hi := PiLp.norm_apply_le (faceOffset p (baseSite D s p)) i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans ((hb p).2.trans ((by linarith : 4 * D * s ≤ 20 * D * s).trans (Nat.le_ceil _)))
  refine ⟨p, hp, hF, hFA, hpF, htest, hbase, ?_, hperiod⟩
  intro x hx
  by_contra! h
  exact hx (flat_window_of_faceOffset hD hh htt (by linarith))

end SigmaModel.DelSampleJoin

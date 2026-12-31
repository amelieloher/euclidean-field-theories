module

public import KPZ.Proofs.Sec11.Derivative.DiskGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.MetricSpace.ProperSpace
import KPZ.Proofs.Common.Lattice

/-! # Finite interior probes and localization of the torus translates -/

open Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- On a fixed compact ball, eventually only the central disk can appear. -/
public theorem mem_central_disk_of_large_side {l : ℝ≥0∞} {R r L : ℝ} {a x : Plane}
    (hR : 0 < R) (hside : R * (L + ‖a‖ + r) ≤ l.toReal) (hx : ‖x‖ ≤ L)
    (hd : R • x ∈ periodicDisk l R a r) : x ∈ Metric.ball a r := by
  obtain ⟨z, hz, hd⟩ := hd
  rw [dist_eq_norm, ← sub_sub, ← smul_sub] at hd
  have hz₀ : z = 0 := by
    by_contra h
    have h' := KPZ.lattice_norm_le_of_ne_zero hz h
    have ht := norm_sub_le (R • (x - a)) (R • (x - a) - z)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hR.le] at ht
    have hh := mul_le_mul_of_nonneg_left ((norm_sub_le x a).trans (add_le_add_left hx _)) hR.le
    linarith only [hside, h', ht, hh, hd]
  rw [hz₀, sub_zero, norm_smul, Real.norm_of_nonneg hR.le] at hd
  exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact (mul_lt_mul_iff_right₀ hR).mp hd)

private theorem shrink_ball {a x : Plane} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 ≤ r') (hle : r' ≤ r) (hx : x ∈ Metric.closedBall a r) :
    ∃ z ∈ Metric.closedBall a r', dist z x ≤ r - r' := by
  let k := r' / r
  let z := a + k • (x - a)
  have hk : 0 ≤ k := div_nonneg hr' hr.le
  have hkl : k ≤ 1 := (div_le_one hr).2 hle
  have hz : z - a = k • (x - a) := by dsimp [z]; abel
  have hzx : z - x = (k - 1) • (x - a) := by
    rw [sub_smul, one_smul]
    dsimp [z]
    abel
  have hx' : ‖x - a‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, hz, norm_smul, Real.norm_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_left hx' hk).trans_eq (div_mul_cancel₀ _ hr.ne')
  · rw [dist_eq_norm, hzx, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hkl)]
    exact (mul_le_mul_of_nonneg_left hx' (neg_nonneg.mpr (sub_nonpos.mpr hkl))).trans_eq
      (by dsimp [k]; field_simp; ring)

/-- Every point of the enlarged disk is within the growth of its radius
of a point in the original closed disk. -/
public theorem enlarged_disk_near_closed {a x : Plane} {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hx : x ∈ Metric.ball a (r + k)) : ∃ z ∈ Metric.closedBall a r, dist z x ≤ k := by
  obtain ⟨z, hz, h⟩ := shrink_ball (add_pos_of_pos_of_nonneg hr hk) hr.le
    (le_add_of_nonneg_right hk) (Metric.ball_subset_closedBall hx)
  exact ⟨z, hz, by linarith⟩

/-- A finite collection of centers in the shrunken disk approximates the
minimum over the full disk. -/
public theorem interior_disk_net (a : Plane) {r k : ℝ} (hk : 0 < k) (hr : 3 * k < r) :
    ∃ N : Finset Plane,
      (∀ q ∈ N, dist q a < r - 2 * k) ∧
      ∀ x ∈ Metric.closedBall a r, ∃ q ∈ N, dist q x ≤ 4 * k := by
  classical
  let K := Metric.closedBall a (r - 3 * k)
  obtain ⟨N, hNK, hfin, hcov⟩ := (isCompact_closedBall a (r - 3 * k)).finite_cover_balls hk
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro q hq
    have hn : q ∈ N := hfin.mem_toFinset.mp hq
    have hq' := Metric.mem_closedBall.mp (hNK hn)
    linarith
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := shrink_ball (show 0 < r by linarith)
      (show 0 ≤ r - 3 * k by linarith) (show r - 3 * k ≤ r by linarith) hx
    have hz' : z ∈ K := hz
    obtain ⟨q, hqN, hq⟩ := mem_iUnion₂.mp (hcov hz')
    have hh : dist q z < k := by rw [dist_comm]; exact Metric.mem_ball.mp hq
    exact ⟨q, hfin.mem_toFinset.mpr hqN, (dist_triangle q z x).trans (by linarith)⟩

end KPZ.DerivativeProof

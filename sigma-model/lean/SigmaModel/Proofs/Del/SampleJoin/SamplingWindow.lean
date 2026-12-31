module

public import SigmaModel.Proofs.Del.SampleJoin.SampleGeometry

/-!
# Buffered lattice windows in DelSampleJoin

The continuum support, the D4 readout window, the radial blend, and the
lattice ball are nested with room for bonds and cutoff neighborhoods,
as required in P2:L4505–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

@[expose] def bufferRadius (r : ℝ) : ℝ := 200 * (r + 10) + 1

@[expose] def blendRadius (r : ℝ) : ℝ := 1000 * (r + 10)

@[expose] def pathRadius (r : ℝ) : ℝ := 1000 * (blendRadius r + 10)

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem ball_subset_of_le {o : Site R R} {m n : ℕ} (h : m ≤ n) : ball o m ⊆ ball o n :=
  fun _ hx => (JoinCutoff.mem_ball_iff _ _ _).2 ((JoinCutoff.mem_ball_iff _ _ _).1 hx |>.trans h)

theorem norm_nodePoint_le_of_mem_ceil {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    {o x : Site R R} (hx : x ∈ ball o (Nat.ceil (a / h))) :
    ‖nodePoint h o x‖ ≤ 2 * a + 2 * h := by
  have hceil := (Nat.ceil_lt_add_one (div_nonneg ha hh.le)).le
  have hu := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ 2 * h)
  have he : (2 * h) * (a / h + 1) = 2 * a + 2 * h := by field_simp
  exact (norm_nodePoint_le_of_mem_ball hh.le hx).trans (hu.trans_eq he)

theorem readout_node_in_buffer {h r : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hr : 1 ≤ r)
    {o x : Site R R} (hx : x ∈ ball o (Nat.ceil (100 * (r + 10) / h))) :
    nodePoint h o x ∈ joinContRegion (bufferRadius r) := by
  apply Metric.mem_ball.mpr
  rw [dist_zero_right]
  have hb := norm_nodePoint_le_of_mem_ceil hh (by linarith : 0 ≤ 100 * (r + 10)) hx
  change ‖nodePoint h o x‖ < bufferRadius r + 2
  unfold bufferRadius
  linarith

theorem readout_node_in_plateau {h r : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hr : 1 ≤ r)
    {o x : Site R R} (hx : x ∈ ball o (Nat.ceil (100 * (r + 10) / h))) :
    ‖nodePoint h o x‖ ≤ blendRadius r - 1 := by
  have hb := norm_nodePoint_le_of_mem_ceil hh (by linarith : 0 ≤ 100 * (r + 10)) hx
  unfold blendRadius
  linarith

theorem support_node_off {h r : ℝ} (hh : 0 < h)
    {o x : Site R R} (hx : x ∉ ball o (Nat.ceil (r / h))) :
    nodePoint h o x ∈ (Metric.ball (0 : E2) r)ᶜ := by
  intro hmem
  apply hx
  exact mem_ball_of_norm_nodePoint_le hh (by simpa only [Metric.mem_ball, dist_zero_right] using
    (show dist (nodePoint h o x) 0 < r from hmem).le)

end SigmaModel.DelSampleJoin

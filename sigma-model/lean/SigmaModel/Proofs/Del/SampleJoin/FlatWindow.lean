module

public import SigmaModel.Proofs.Del.SampleJoin.FaceGeometry
public import SigmaModel.Proofs.Del.SampleJoin.SamplingWindow

/-!
# Flat lattice windows within each continuum insertion for DelSampleJoin

The continuum cutoff ratio is chosen large enough to contain both the
shrinking profile and the D4 sampling windows, P2:L4509–4517.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem insertionDisk_radius {r d : ℝ} (hd : 0 ≤ d) {z : E2}
    (h : Metric.closedBall z d ⊆ Metric.ball 0 r) :
    ‖z‖ < r ∧ d < r := by
  have hz : z ∈ Metric.ball (0 : E2) r := h (Metric.mem_closedBall_self hd)
  have hzn : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  let e : E2 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he₁ : ‖d • e‖ = d := by rw [norm_smul, Real.norm_of_nonneg hd, he, mul_one]
  have hpos : z + d • e ∈ Metric.closedBall z d := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, he₁]
  have hneg : z - d • e ∈ Metric.closedBall z d := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, he₁]
  have h₁ := h hpos
  have h₂ := h hneg
  rw [Metric.mem_ball, dist_zero_right] at h₁ h₂
  have hb := norm_sub_le (z + d • e) (z - d • e)
  have he₂ : z + d • e - (z - d • e) = (2 * d) • e := by
    rw [two_mul, add_smul]
    abel
  rw [he₂, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at hb
  exact ⟨hzn, by linarith⟩

omit [NeZero R] in
theorem norm_faceSite_zero_le : ‖faceSite (0, 0)‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, faceSite]

omit [NeZero R] in
theorem siteDist_le_of_mem_ball {p x : Site R R} {n : ℕ} (hx : x ∈ ball p n) :
    siteDist x p ≤ 2 * n := by
  apply (MovesMixture.siteDist_le_two_mul x p).trans
  rw [JoinCutoff.mem_ball_iff, JoinCutoff.radius_eq_maxDist] at hx
  omega

theorem flat_window_nodes {D D' t h r : ℝ} (hD : 1 ≤ D) (hDD : 10000 * (D + 1) ≤ D')
    (hh : 0 < h) (ht : h ≤ t) (hh₁ : h ≤ 1) (hr : 1 ≤ r)
    (hside : 100000 * (r + 5) / h < R)
    {o p : Site R R} {z : E2} (hz : ‖facePoint h o p - z‖ ≤ h)
    (hS : Metric.closedBall z (3 * D' * t) ⊆ Metric.ball 0 r) :
    let W := ball p (Nat.ceil (100 * (2 * D + 12) * (t / h)))
    ∀ x ∈ W, nodePoint h o x ∈ Metric.closedBall z (3 * D' * t) ∧
      2 * (siteDist x o + siteDist p o) < R := by
  intro W x hx
  have ht₀ : 0 < t := hh.trans_le ht
  have hD' : 0 < D' := by linarith
  obtain ⟨hzn, hrho⟩ := insertionDisk_radius (by positivity) hS
  have hhalf : ‖h • faceSite (0, 0)‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact (mul_le_mul_of_nonneg_left norm_faceSite_zero_le hh.le).trans_eq (mul_one _)
  have hnp : ‖nodePoint h o p‖ ≤ r + 2 := by
    have ht₁ := norm_sub_le (facePoint h o p - z) (-z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht₁
    have ht₂ := norm_add_le (facePoint h o p) (h • faceSite (0, 0))
    have he : facePoint h o p + h • faceSite (0, 0) = nodePoint h o p := by
      unfold facePoint
      abel
    rw [he] at ht₂
    linarith
  have hp := siteDist_le_of_mem_ball (mem_ball_of_norm_nodePoint_le hh hnp)
  have hx' := siteDist_le_of_mem_ball hx
  let M := 100 * (2 * D + 12)
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hM' : 2 * M + 4 ≤ 3 * D' := by dsimp [M]; linarith
  have hMt : (2 * M + 4) * t ≤ 3 * D' * t := by
    have hh := mul_le_mul_of_nonneg_right hM' ht₀.le
    linarith only [hh]
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg hM (div_nonneg ht₀.le hh.le))).le
  have hceil' := (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ r + 2) hh.le)).le
  have hmul (a : ℝ) : h * (a * (t / h) + 1) = a * t + h := by field_simp
  have hmul' : h * ((r + 2) / h + 1) = r + 2 + h := by field_simp
  have hcp := mul_le_mul_of_nonneg_left hceil hh.le
  have hco := mul_le_mul_of_nonneg_left hceil' hh.le
  rw [hmul] at hcp
  rw [hmul'] at hco
  have hper : 2 * (siteDist x o + siteDist p o) < R := by
    have htri := Bg.PathGeometry.dist_triangle x p o
    have htri' : (siteDist x o : ℝ) ≤ (siteDist x p : ℝ) + siteDist p o := by exact_mod_cast htri
    have hp' : (siteDist p o : ℝ) ≤ 2 * (Nat.ceil ((r + 2) / h) : ℝ) := by exact_mod_cast hp
    have hx'' : (siteDist x p : ℝ) ≤ 2 * (Nat.ceil (M * (t / h)) : ℝ) := by exact_mod_cast hx'
    have hbound : (2 : ℝ) * ((siteDist x o : ℝ) + siteDist p o) ≤
        4 * (Nat.ceil (M * (t / h)) : ℝ) + 8 * (Nat.ceil ((r + 2) / h) : ℝ) := by linarith
    have hb := mul_le_mul_of_nonneg_left hbound hh.le
    have hbig := (div_lt_iff₀ hh).mp hside
    have hgoal : (2 : ℝ) * ((siteDist x o : ℝ) + siteDist p o) < R := by
      apply (mul_lt_mul_iff_left₀ hh).mp
      nlinarith only [hb, hcp, hco, hbig, hrho, hMt, hh₁, ht₀, hr]
    exact_mod_cast hgoal
  refine ⟨?_, hper⟩
  have hface := norm_add_le (nodePoint h p x) (h • faceSite (0, 0))
  rw [← faceOffset_eq_nodePoint_add, ← nodePoint_sub_facePoint h hper] at hface
  have hsum := norm_add_le (nodePoint h o x - facePoint h o p) (facePoint h o p - z)
  rw [sub_add_sub_cancel] at hsum
  have hn := norm_nodePoint_le_of_mem_ball hh.le hx
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  nlinarith only [hface, hsum, hn, hz, hhalf, hcp, hMt, ht]

theorem flat_window_of_faceOffset {D t h : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (ht : h ≤ t)
    {p x : Site R R} (hx : ‖faceOffset p x‖ ≤ 2 * D * (t / h)) :
    x ∈ ball p (Nat.ceil (100 * (2 * D + 12) * (t / h))) := by
  have hth : 1 ≤ t / h := (le_div_iff₀ hh).mpr (by simpa using ht)
  have hn := norm_sub_le ((1 : ℝ) • faceOffset p x) ((1 : ℝ) • faceSite (0, 0))
  simp only [one_smul] at hn
  have hoff : nodePoint 1 p x + faceSite (0, 0) = faceOffset p x := by
    simpa only [one_smul] using (faceOffset_eq_nodePoint_add 1 p x).symm
  have heq : faceOffset p x - faceSite (0, 0) = nodePoint 1 p x := by
    rw [← hoff, add_sub_cancel_right]
  rw [heq] at hn
  have he : 2 * D * (t / h) + 1 ≤ 100 * (2 * D + 12) * (t / h) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hth), hth, hD]
  have hn' : ‖nodePoint 1 p x‖ ≤ 100 * (2 * D + 12) * (t / h) :=
    hn.trans ((add_le_add hx norm_faceSite_zero_le).trans he)
  simpa only [div_one] using mem_ball_of_norm_nodePoint_le (h := 1) zero_lt_one hn'

theorem flat_window_has_testSquare {D t h s : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (ht : h ≤ t)
    (hs : 0 ≤ s) (hS : s ≤ t / h) (p : Site R R) :
    testSquare D s p ⊆ ball p (Nat.ceil (100 * (2 * D + 12) * (t / h))) := by
  apply (testSquare_subset_ball p).trans
  apply ball_subset_of_le
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * D * s)).le
  have hmul := mul_le_mul_of_nonneg_left hS (show 0 ≤ 20 * D by positivity)
  have hth : 1 ≤ t / h := (le_div_iff₀ hh).mpr (by simpa using ht)
  have he : (Nat.ceil (20 * D * s) : ℝ) + 1 ≤ 100 * (2 * D + 12) * (t / h) := by
    nlinarith only [hceil, hmul, hth, hD, mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hth)]
  exact_mod_cast he.trans (Nat.le_ceil _)

omit [NeZero R] in
theorem flat_window_period {D D' t h r : ℝ} (hD : 1 ≤ D) (hDD : 10000 * (D + 1) ≤ D')
    (hh : 0 < h) (ht : h ≤ t) {z : E2}
    (hS : Metric.closedBall z (3 * D' * t) ⊆ Metric.ball 0 r)
    (hside : 100000 * (r + 5) / h < R)
    {u : ℝ} (hU : u ≤ t / h) : 100000 * (2 * D + 7) / u⁻¹ < R := by
  have hD' : 0 < D' := by linarith
  have ht₀ := hh.trans_le ht
  have hrho := (insertionDisk_radius (by positivity) hS).2
  have hcoeff : 2 * D + 7 ≤ 3 * D' := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff ht₀.le
  have hhu := (le_div_iff₀ hh).mp hU
  have hbound := mul_le_mul_of_nonneg_left hhu (show 0 ≤ 100000 * (2 * D + 7) by positivity)
  have hbig := (div_lt_iff₀ hh).mp hside
  rw [div_inv_eq_mul]
  apply (mul_lt_mul_iff_left₀ hh).mp
  linarith only [hbound, hmul, hrho, hbig]

end SigmaModel.DelSampleJoin

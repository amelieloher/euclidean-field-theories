module

public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Trace
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Cutoff
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Normalization
public import SigmaModel.Proofs.Compact.Minimum.Chart

/-! # The normalized collar homotopy (C2, P2:L4217–4219) -/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.JoinContNormalizeCollar

noncomputable section

/-- Data controlling the homotopy on the compressed strip. -/
structure CollarData (R ρ s ε : ℝ) (w : JoinContField) (c : Sph 3) : Prop where
  width : 0 < s
  room : Real.exp (ρ + 4 * s) < R
  tolerance : ε ≤ 1 / 12
  regular : JoinContRegular R w
  compressed : ∀ u ∈ Icc (ρ - s) (ρ + s), ∀ θ, w (joinPolar u θ) = w (joinPolar ρ θ)
  defect : joinTraceDefect w c ρ 0 ≤ ε

variable {R ρ s ε : ℝ} {w : JoinContField} {c : Sph 3}

/-- The interpolation before normalization. -/
def raw (ρ s : ℝ) (w : JoinContField) (c : Sph 3) (t : ℝ) (x : E2) : Amb 3 :=
  w x + (t * cutoff ρ s x) • ((c : Amb 3) - w x)

/-- Outside the region of unit values the path is the original field. -/
def path (R ρ s : ℝ) (w : JoinContField) (c : Sph 3) (t : ℝ) (x : E2) : Amb 3 :=
  by
    classical
    exact if x ∈ joinContRegion R then NormedSpace.normalize (raw ρ s w c t x) else w x

theorem CollarData.polar_mem_region (h : CollarData R ρ s ε w c) {u : ℝ} (hu : u ≤ ρ + s) (θ : ℝ) :
    joinPolar u θ ∈ joinContRegion R := by
  rw [joinContRegion, Metric.mem_ball, dist_zero_right, JoinContMean.polar_norm]
  have : u ≤ ρ + 4 * s := by linarith [h.width]
  linarith [(Real.exp_le_exp.mpr this).trans_lt h.room]

theorem CollarData.trace_bound (h : CollarData R ρ s ε w c) (θ : ℝ) :
    ‖w (joinPolar ρ θ) - (c : Amb 3)‖ ≤ 3 * ε :=
  trace_chord (by
    simpa only [joinContRegion, Metric.mem_ball, dist_zero_right, JoinContMean.polar_norm]
      using h.polar_mem_region (by linarith [h.width] : ρ ≤ ρ + s) θ) h.regular h.defect θ

theorem path_eq_of_cutoff_zero (hw : JoinContRegular R w) {t : ℝ} {x : E2}
    (hx : cutoff ρ s x = 0) : path R ρ s w c t x = w x := by
  by_cases hm : x ∈ joinContRegion R
  · rw [path, ite_eq_left hm, raw, hx, mul_zero, zero_smul, add_zero]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (hw.2 _ hm)
  · simp [path, hm]

theorem path_start (hw : JoinContRegular R w) : path R ρ s w c 0 = w := by
  funext x
  by_cases hx : x ∈ joinContRegion R
  · rw [path, ite_eq_left hx, raw, zero_mul, zero_smul, add_zero]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (hw.2 x hx)
  · simp [path, hx]

/-- The normalization denominators stay uniformly above one half. -/
theorem raw_norm (h : CollarData R ρ s ε w c) {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : E2} (hx : x ∈ joinContRegion R) : 1 / 2 < ‖raw ρ s w c t x‖ := by
  by_cases hχ : cutoff ρ s x = 0
  · rw [raw, hχ, mul_zero, zero_smul, add_zero, h.regular.2 x hx]
    norm_num
  have hinner : Real.exp (ρ - s / 2) < ‖x‖ :=
    lt_of_not_ge fun hh => hχ (cutoff_zero_inner h.width hh)
  have houter : ‖x‖ < Real.exp (ρ + s / 2) :=
    lt_of_not_ge fun hh => hχ (cutoff_zero_outer h.width hh)
  have hx0 := (Real.exp_pos _).trans hinner
  obtain ⟨θ, hθ⟩ := exists_joinPolar (norm_pos_iff.mp hx0)
  have ha := Real.log_lt_log (Real.exp_pos _) hinner
  have hb := Real.log_lt_log hx0 houter
  rw [Real.log_exp] at ha hb
  have hc : ‖(c : Amb 3) - w x‖ ≤ 3 * ε := by
    rw [norm_sub_rev, ← hθ, h.compressed _ ⟨by linarith [h.width], by linarith [h.width]⟩ θ]
    exact h.trace_bound θ
  have hχm := cutoff_mem ρ s x
  have htχ : t * cutoff ρ s x ∈ Icc 0 1 :=
    ⟨mul_nonneg ht.1 hχm.1, (mul_le_mul_of_nonneg_right ht.2 hχm.1).trans
      (by simpa using hχm.2)⟩
  have hj : ‖(t * cutoff ρ s x) • ((c : Amb 3) - w x)‖ ≤ 3 * ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htχ.1]
    exact (mul_le_mul_of_nonneg_right htχ.2 (norm_nonneg _)).trans (by simpa using hc)
  have he := norm_sub_norm_le (w x) (raw ρ s w c t x)
  rw [h.regular.2 x hx, show w x - raw ρ s w c t x =
    -((t * cutoff ρ s x) • ((c : Amb 3) - w x)) by simp [raw], norm_neg] at he
  linarith [h.tolerance]

theorem raw_joint_smooth (h : CollarData R ρ s ε w c) (t : ℝ) {x : E2}
    (hx : x ∈ joinContRegion R) :
    ContDiffAt ℝ 2 (fun tx : ℝ × E2 => raw ρ s w c tx.1 tx.2) (t, x) := by
  have hw : ContDiffAt ℝ 2 (fun tx : ℝ × E2 => w tx.2) (t, x) :=
    (h.regular.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).comp _ contDiffAt_snd
  have hχ : ContDiffAt ℝ 2 (fun tx : ℝ × E2 => cutoff ρ s tx.2) (t, x) :=
    (cutoff_smooth h.width).contDiffAt.comp _ contDiffAt_snd
  exact hw.add ((contDiffAt_fst.mul hχ).smul (contDiffAt_const.sub hw))

theorem path_joint_smooth (h : CollarData R ρ s ε w c) {t : ℝ} (ht : t ∈ Icc 0 1)
    {x : E2} (hx : x ∈ joinContRegion R) :
    ContDiffAt ℝ 2 (fun tx : ℝ × E2 => path R ρ s w c tx.1 tx.2) (t, x) := by
  have h0 := norm_pos_iff.mp (lt_trans (by norm_num) (raw_norm h ht hx))
  have hn : ContDiffAt ℝ 2 (NormedSpace.normalize (V := Amb 3)) (raw ρ s w c t x) :=
    (CompactMinimumTools.hat_contDiffAt h0).of_le (by simp)
  refine (hn.comp (t, x) (raw_joint_smooth h t hx)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx)] with y hy
  exact ite_eq_left (show y.2 ∈ joinContRegion R from hy)

theorem raw_on_polar_strip (h : CollarData R ρ s ε w c) {u : ℝ}
    (hu : u ∈ Icc (ρ - s) (ρ + s)) (t θ : ℝ) :
    raw ρ s w c t (joinPolar u θ) =
      w (joinPolar ρ θ) + (t * beta ((u - ρ) / s)) • ((c : Amb 3) - w (joinPolar ρ θ)) := by
  rw [raw, cutoff_polar, h.compressed _ hu θ]

theorem path_regular (h : CollarData R ρ s ε w c) {t : ℝ} (ht : t ∈ Icc 0 1) :
    JoinContRegular R (path R ρ s w c t) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact ((path_joint_smooth h ht hx).comp (f := fun y : E2 => (t, y)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · rw [path, ite_eq_left hx]
    exact NormedSpace.norm_normalize (norm_pos_iff.mp
      (lt_trans (by norm_num) (raw_norm h ht hx)))

theorem path_value_continuous (h : CollarData R ρ s ε w c) :
    ContinuousOn (fun tx : ℝ × E2 => path R ρ s w c tx.1 tx.2)
      (Icc 0 1 ×ˢ joinContRegion R) :=
  fun _ htx => (path_joint_smooth h htx.1 htx.2).continuousAt.continuousWithinAt

theorem path_spatial_continuous (h : CollarData R ρ s ε w c) :
    ContinuousOn (fun tx : ℝ × E2 => fderiv ℝ (path R ρ s w c tx.1) tx.2)
      (Icc 0 1 ×ˢ joinContRegion R) := by
  have hd : ContinuousOn (fderiv ℝ (fun tx : ℝ × E2 => path R ρ s w c tx.1 tx.2))
      (Icc 0 1 ×ˢ joinContRegion R) := fun _ htx =>
    ((path_joint_smooth h htx.1 htx.2).continuousAt_fderiv (by norm_num)).continuousWithinAt
  refine (hd.clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ E2))).congr fun tx htx => ?_
  exact (((path_joint_smooth h htx.1 htx.2).differentiableAt (by norm_num)).hasFDerivAt.comp
    (f := fun z : E2 => (tx.1, z)) tx.2 (hasFDerivAt_prodMk_right tx.1 tx.2)).fderiv

theorem path_speed (h : CollarData R ρ s ε w c) {t t' : ℝ}
    (ht : t ∈ Icc 0 1) {x : E2} (hx : x ∈ joinContRegion R) :
    ‖path R ρ s w c t x - path R ρ s w c t' x‖ ≤ 8 * |t - t'| := by
  have hraw : ‖raw ρ s w c t x - raw ρ s w c t' x‖ ≤ 2 * |t - t'| := by
    have hd : ‖(c : Amb 3) - w x‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [h.regular.2 x hx])
    have hχ := cutoff_mem ρ s x
    have he : raw ρ s w c t x - raw ρ s w c t' x =
        ((t - t') * cutoff ρ s x) • ((c : Amb 3) - w x) := by
      rw [raw, raw, add_sub_add_left_eq_sub, sub_mul, sub_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1]
    calc
      _ ≤ (|t - t'| * 1) * 2 := by gcongr; exact hχ.2
      _ = _ := by ring
  have hn := raw_norm h ht hx
  have hcoef : 2 / ‖raw ρ s w c t x‖ ≤ 4 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  simp only [path, ite_eq_left hx]
  exact (norm_normalize_sub_le (norm_pos_iff.mp (by linarith))).trans
    (by simpa only [← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using
      (mul_le_mul hcoef hraw (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)))

theorem path_on_polar_strip (h : CollarData R ρ s ε w c) {u : ℝ}
    (hu : u ∈ Icc (ρ - s) (ρ + s)) (t θ : ℝ) :
    path R ρ s w c t (joinPolar u θ) =
      NormedSpace.normalize (w (joinPolar ρ θ) +
        (t * beta ((u - ρ) / s)) • ((c : Amb 3) - w (joinPolar ρ θ))) := by
  rw [path, ite_eq_left (h.polar_mem_region hu.2 θ), raw, cutoff_polar, h.compressed _ hu θ]

theorem path_collar (h : CollarData R ρ s ε w c) :
    JoinContCollar (path R ρ s w c 1) (Real.exp ρ) c := by
  let a := Real.exp (ρ - s / 4)
  let b := Real.exp (ρ + s / 4)
  let r := Real.exp ρ
  have ha : a < r := Real.exp_lt_exp.mpr (by linarith [h.width])
  have hb : r < b := Real.exp_lt_exp.mpr (by linarith [h.width])
  let d := min (r - a) (b - r)
  refine ⟨d, lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), ?_, ?_⟩
  · have h0 : 0 < a := Real.exp_pos _
    exact (min_le_left _ _).trans_lt (by linarith)
  intro x hx
  have hinner : a < ‖x‖ := by linarith [(abs_lt.mp hx).1, min_le_left (r - a) (b - r)]
  have houter : ‖x‖ < b := by linarith [(abs_lt.mp hx).2, min_le_right (r - a) (b - r)]
  have hx0 := (Real.exp_pos _).trans hinner
  have h1 := Real.log_lt_log (Real.exp_pos _) hinner
  have h2 := Real.log_lt_log hx0 houter
  dsimp [a, b] at h1 h2
  rw [Real.log_exp] at h1 h2
  have hχ : cutoff ρ s x = 1 := by
    obtain ⟨θ, hθ⟩ := exists_joinPolar (norm_pos_iff.mp hx0)
    conv_lhs => rw [← hθ, cutoff_polar]
    refine beta_one (abs_le.mpr ⟨?_, ?_⟩)
    · apply (le_div_iff₀ h.width).2
      linarith
    · apply (div_le_iff₀ h.width).2
      linarith
  have hmem : x ∈ joinContRegion R := by
    rw [joinContRegion, Metric.mem_ball, dist_zero_right]
    have hbR : b ≤ Real.exp (ρ + 4 * s) :=
      Real.exp_le_exp.mpr (by linarith [h.width])
    linarith [houter.trans_le hbR, h.room]
  rw [path, ite_eq_left hmem, raw, hχ, mul_one, one_smul,
    show w x + ((c : Amb 3) - w x) = c by abel]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)

end

end SigmaModel.JoinContNormalizeCollar

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real

/-! # The odd affine compression family for `JoinContRadialMap`
referee C2, replacing the collar construction of P2:L4207–4219. For `0 ≤ d ≤ 2s` the
function `ramp s d` vanishes on `[-d, d]`, is affine with slope `3s / (3s - d) ≤ 3` up to
`|v| = 3s`, and is the identity beyond.
-/

public section

namespace SigmaModel.JoinContRadialMap

/-- The slope of the affine part. -/
noncomputable def rampSlope (s d : ℝ) : ℝ := 3 * s / (3 * s - d)

/-- The compression before smoothing. -/
noncomputable def ramp (s d v : ℝ) : ℝ :=
  min (max v (rampSlope s d * (v + d))) (max (min v (rampSlope s d * (v - d))) 0)

variable {s d d' v h : ℝ}

theorem one_le_rampSlope (hs : 0 < s) (hd : 0 ≤ d) (hd' : d ≤ 2 * s) : 1 ≤ rampSlope s d := by
  rw [rampSlope, one_le_div (by linarith)]
  linarith

theorem rampSlope_le (hs : 0 < s) (hd : d ≤ 2 * s) : rampSlope s d ≤ 3 := by
  rw [rampSlope, div_le_iff₀ (by linarith)]
  linarith

theorem continuous_ramp (s : ℝ) {D : ℝ → ℝ} (hs : 0 < s) (hD : Continuous D)
    (hle : ∀ t, D t ≤ 2 * s) : Continuous fun p : ℝ × ℝ => ramp s (D p.1) p.2 := by
  have hk : Continuous fun p : ℝ × ℝ => rampSlope s (D p.1) :=
    continuous_const.div (continuous_const.sub (hD.comp continuous_fst))
      fun p => by linarith [hle p.1]
  have hd : Continuous fun p : ℝ × ℝ => D p.1 := hD.comp continuous_fst
  exact (continuous_snd.max (hk.mul (continuous_snd.add hd))).min
    ((continuous_snd.min (hk.mul (continuous_snd.sub hd))).max continuous_const)

theorem ramp_neg (s d v : ℝ) : ramp s d (-v) = -ramp s d v := by
  unfold ramp
  set k := rampSlope s d
  have e1 : k * (-v + d) = -(k * (v - d)) := by ring
  have e2 : k * (-v - d) = -(k * (v + d)) := by ring
  rw [e1, e2, max_neg_neg, min_neg_neg]
  set a := min v (k * (v - d)) with ha
  set b := max v (k * (v + d)) with hb
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have key : max a (min b 0) = min b (max a 0) := by
    rw [max_min_distrib_left, max_eq_right hab]
  rw [← key, ← neg_zero, max_neg_neg, min_neg_neg, neg_zero]

theorem monotone_ramp (s : ℝ) (hk : 0 ≤ rampSlope s d) : Monotone (ramp s d) := by
  have m1 : Monotone fun v => rampSlope s d * (v + d) := fun a b hab =>
    mul_le_mul_of_nonneg_left (by linarith) hk
  have m2 : Monotone fun v => rampSlope s d * (v - d) := fun a b hab =>
    mul_le_mul_of_nonneg_left (by linarith) hk
  exact (monotone_id.max m1).min ((monotone_id.min m2).max monotone_const)

theorem lipschitz_ramp (hs : 0 < s) (hd : 0 ≤ d) (hd' : d ≤ 2 * s) :
    LipschitzWith 3 (ramp s d) := by
  have k1 := one_le_rampSlope hs hd hd'
  have k3 := rampSlope_le hs hd'
  have aff : ∀ c : ℝ, LipschitzWith 3 fun v => rampSlope s d * (v + c) := fun c => by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, add_sub_add_right_eq_sub, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ rampSlope s d)]
    exact mul_le_mul_of_nonneg_right (by simpa using k3) (abs_nonneg _)
  have id3 : LipschitzWith 3 fun v : ℝ => v := LipschitzWith.id.weaken (by norm_num)
  have h1 := id3.max (aff d)
  have h2 := (id3.min (aff (-d))).max_const 0
  simp only [max_self, ← sub_eq_add_neg] at h1 h2
  have h3 := h1.min h2
  rw [max_self] at h3
  exact h3

/-- Above `d` the ramp is the smaller of the identity and the affine part. -/
theorem ramp_of_le (hk : 0 ≤ rampSlope s d) (hd : 0 ≤ d) (hv : d ≤ v) :
    ramp s d v = min v (rampSlope s d * (v - d)) := by
  have h0 : 0 ≤ min v (rampSlope s d * (v - d)) :=
    le_min (hd.trans hv) (mul_nonneg hk (by linarith))
  rw [ramp, max_eq_left h0, min_eq_right]
  exact (min_le_left _ _).trans (le_max_left _ _)

theorem ramp_add_le (hk : 1 ≤ rampSlope s d) (hd : 0 ≤ d) (hv : d ≤ v) (hh : 0 ≤ h) :
    ramp s d v + h ≤ ramp s d (v + h) := by
  have k0 : 0 ≤ rampSlope s d := by linarith
  rw [ramp_of_le k0 hd hv, ramp_of_le k0 hd (by linarith), ← min_add_add_right]
  refine min_le_min le_rfl ?_
  linarith [show rampSlope s d * (v + h - d) =
    rampSlope s d * (v - d) + rampSlope s d * h by ring, le_mul_of_one_le_left hh hk]

theorem ramp_eq_zero (hk : 0 ≤ rampSlope s d) (hv : |v| ≤ d) : ramp s d v = 0 := by
  have pos : ∀ w, 0 ≤ w → w ≤ d → ramp s d w = 0 := fun w w0 wd => by
    have h1 : min w (rampSlope s d * (w - d)) ≤ 0 :=
      (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hk (by linarith))
    rw [ramp, max_eq_right h1, min_eq_right]
    exact w0.trans (le_max_left _ _)
  rcases le_total 0 v with h0 | h0
  · exact pos v h0 ((le_abs_self v).trans hv)
  · have := pos (-v) (by linarith) ((neg_le_abs v).trans hv)
    rw [ramp_neg] at this
    linarith

private theorem sub_rampSlope_mul (h : 3 * s - d ≠ 0) (v : ℝ) :
    v - rampSlope s d * (v - d) = d * (3 * s - v) / (3 * s - d) := by
  rw [rampSlope]
  field_simp
  ring

theorem ramp_eq_self (hs : 0 < s) (hd : 0 ≤ d) (hd' : d ≤ 2 * s) (hv : 3 * s ≤ |v|) :
    ramp s d v = v := by
  have k0 : 0 ≤ rampSlope s d := zero_le_one.trans (one_le_rampSlope hs hd hd')
  have pos : ∀ w, 3 * s ≤ w → ramp s d w = w := fun w hw => by
    rw [ramp_of_le k0 hd (by linarith), min_eq_left]
    have h := sub_rampSlope_mul (s := s) (d := d) (by linarith) w
    have : d * (3 * s - w) / (3 * s - d) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd (by linarith))
        (by linarith)
    linarith
  rcases le_total 0 v with h0 | h0
  · exact pos v (by rwa [abs_of_nonneg h0] at hv)
  · have := pos (-v) (by rwa [abs_of_nonpos h0] at hv)
    rw [ramp_neg] at this
    linarith

theorem ramp_zero (hs : 0 < s) (v : ℝ) : ramp s 0 v = v := by
  have h : rampSlope s 0 = 1 := by
    rw [rampSlope, sub_zero, div_self (by positivity)]
  simp [ramp, h]

private theorem abs_ramp_sub_of_le (hs : 0 < s) (hd : 0 ≤ d) (hdd : d ≤ d') (hd' : d' ≤ 2 * s)
    (hv : 0 ≤ v) : |ramp s d v - ramp s d' v| ≤ 3 * (d' - d) := by
  have d0' : 0 ≤ d' := hd.trans hdd
  have k0 : 0 ≤ rampSlope s d := zero_le_one.trans (one_le_rampSlope hs hd (hdd.trans hd'))
  have k0' : 0 ≤ rampSlope s d' := zero_le_one.trans (one_le_rampSlope hs d0' hd')
  have rhs : 0 ≤ 3 * (d' - d) := by linarith
  rcases le_total v d with h1 | h1
  · rw [ramp_eq_zero k0 (by rwa [abs_of_nonneg hv]),
      ramp_eq_zero k0' (by rw [abs_of_nonneg hv]; linarith), sub_self, abs_zero]
    exact rhs
  rcases le_total (3 * s) v with h2 | h2
  · rw [ramp_eq_self hs hd (hdd.trans hd') (by rwa [abs_of_nonneg hv]),
      ramp_eq_self hs d0' hd' (by rwa [abs_of_nonneg hv]), sub_self, abs_zero]
    exact rhs
  have n1 : 0 < 3 * s - d := by linarith
  have n2 : 0 < 3 * s - d' := by linarith
  -- below `3s` the affine part lies under the identity
  have below : ∀ e, 0 ≤ e → e ≤ 2 * s → rampSlope s e * (v - e) ≤ v := fun e e0 e2 => by
    have h := sub_rampSlope_mul (s := s) (d := e) (by linarith) v
    have : 0 ≤ e * (3 * s - v) / (3 * s - e) :=
      div_nonneg (mul_nonneg e0 (by linarith)) (by linarith)
    linarith
  have old : ramp s d v = rampSlope s d * (v - d) := by
    rw [ramp_of_le k0 hd h1, min_eq_right (below d hd (hdd.trans hd'))]
  have new : ramp s d' v = max (rampSlope s d' * (v - d')) 0 := by
    rw [ramp, min_eq_right (below d' d0' hd'), min_eq_right]
    exact max_le ((below d' d0' hd').trans (le_max_left _ _))
      (hv.trans (le_max_left _ _))
  have diff : rampSlope s d * (v - d) - rampSlope s d' * (v - d') =
      rampSlope s d' * ((3 * s - v) / (3 * s - d)) * (d' - d) := by
    have := n1.ne'
    have := n2.ne'
    unfold rampSlope
    field_simp
    ring
  have q0 : 0 ≤ (3 * s - v) / (3 * s - d) := div_nonneg (by linarith) n1.le
  have q1 : (3 * s - v) / (3 * s - d) ≤ 1 := (div_le_one n1).2 (by linarith)
  have lo : 0 ≤ rampSlope s d * (v - d) - rampSlope s d' * (v - d') := by
    rw [diff]
    exact mul_nonneg (mul_nonneg k0' q0) (by linarith)
  have hi : rampSlope s d * (v - d) - rampSlope s d' * (v - d') ≤ 3 * (d' - d) := by
    rw [diff]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact (mul_le_of_le_one_right k0' q1).trans (rampSlope_le hs hd')
  have nn : 0 ≤ rampSlope s d * (v - d) := mul_nonneg k0 (by linarith)
  have m1 := le_max_left (rampSlope s d' * (v - d')) 0
  have m2 : max (rampSlope s d' * (v - d')) 0 ≤ rampSlope s d * (v - d) :=
    max_le (by linarith) nn
  rw [old, new, abs_of_nonneg (by linarith)]
  linarith

/-- The compression depends on the width `d` in a Lipschitz way. -/
theorem abs_ramp_sub_le (hs : 0 < s) (hd : 0 ≤ d) (hd2 : d ≤ 2 * s) (hd' : 0 ≤ d')
    (hd'2 : d' ≤ 2 * s) (v : ℝ) : |ramp s d v - ramp s d' v| ≤ 3 * |d - d'| := by
  have pos : ∀ w, 0 ≤ w → |ramp s d w - ramp s d' w| ≤ 3 * |d - d'| := fun w hw => by
    rcases le_total d d' with h | h
    · rw [abs_sub_comm d, abs_of_nonneg (sub_nonneg.2 h)]
      exact abs_ramp_sub_of_le hs hd h hd'2 hw
    · rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm (ramp s d w)]
      exact abs_ramp_sub_of_le hs hd' h hd2 hw
  rcases le_total 0 v with h0 | h0
  · exact pos v h0
  · have h := pos (-v) (by linarith)
    rw [ramp_neg, ramp_neg, neg_sub_neg, abs_sub_comm] at h
    exact h

end SigmaModel.JoinContRadialMap

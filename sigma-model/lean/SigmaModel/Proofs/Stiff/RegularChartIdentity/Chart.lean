module

public import SigmaModel.Defs.Stiff.Expansion
public import SigmaModel.Proofs.Stiff.JetStep.Pole
public import SigmaModel.Proofs.Stiff.RegularChartIdentity.Jets

/-!
# The formal change at one site for `RegularChartIdentity` (P2:L2709–2713, L2728–2735)

A coarse field in the pole chart has the prediction `T = hat (N e₀ + s ι w)`, and the fine spin
with the coordinate `s y` in the frame transported from the pole to `T` is *exactly* the pole
chart of `s (y + β (s²) w)`. So the change from the moving frames to the fixed pole chart is
`u = y + β w`, with `β = 1 + O(s²)`.

* `spin_change`: the exact identity.
* `jet_beta`: the second order expansion of `β`.
-/

public section

open Filter SigmaModel.DriftWard SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.ReferenceJetStep (transverse driftChart_eq inner_pole_transverse
  inner_transverse norm_transverse)
open scoped Topology

namespace SigmaModel.RegularChartIdentity

variable {d : ℕ}

/-- The pole. -/
@[expose] noncomputable def pole (d : ℕ) : Amb (d + 1) := (Stiff.poleSpin d : Amb (d + 1))

theorem pole_eq : pole d = (ReferenceJetStep.poleSpin d : Amb (d + 1)) := rfl

theorem norm_pole (d : ℕ) : ‖pole d‖ = 1 := by
  simp [pole, Stiff.poleSpin]

theorem inner_pole_pole : inner ℝ (pole d) (pole d) = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, norm_pole, one_pow]

theorem inner_pole_tr (u : Amb d) : inner ℝ (pole d) (transverse d u) = 0 := by
  rw [pole_eq]
  exact inner_pole_transverse u

theorem inner_tr_pole (u : Amb d) : inner ℝ (transverse d u) (pole d) = 0 := by
  rw [real_inner_comm, inner_pole_tr]

theorem poleFrame_eq {X : Type} (x : X) (u : Amb d) :
    poleFrame d X x u = transverse d u := by
  rw [ReferenceJetStep.transverse_apply]
  rfl

theorem driftChart_pole (u : Amb d) :
    driftChart u = √(1 - ‖u‖ ^ 2) • pole d + transverse d u :=
  driftChart_eq u

theorem norm_sq_pole_add (h : ℝ) (m : Amb d) :
    ‖h • pole d + transverse d m‖ ^ 2 = h ^ 2 + ‖m‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, inner_pole_tr, norm_smul, norm_pole,
    norm_transverse, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_driftChart_le {u : Amb d} (hu : ‖u‖ ≤ 1) : ‖driftChart u‖ = 1 := by
  have h : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h2 : ‖driftChart u‖ ^ 2 = 1 := by
    rw [driftChart_pole, norm_sq_pole_add, Real.sq_sqrt h]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- A unit vector with a nonnegative first coordinate is in the pole chart. -/
theorem eq_driftChart {h : ℝ} {m : Amb d} (hh : 0 ≤ h)
    (hn : ‖h • pole d + transverse d m‖ = 1) : h • pole d + transverse d m = driftChart m := by
  have h1 := norm_sq_pole_add h m
  rw [hn, one_pow] at h1
  have h2 : √(1 - ‖m‖ ^ 2) = h := by
    rw [show 1 - ‖m‖ ^ 2 = h ^ 2 by linarith, Real.sqrt_sq hh]
  rw [driftChart_pole, h2]

/-- The transported tangent vector completes the transported pole to a unit vector. -/
theorem norm_sqrt_add_transport {n : ℕ} {e T b : Amb n} (he : ‖e‖ = 1) (hT : ‖T‖ = 1)
    (heb : inner ℝ e b = 0) (hc : 1 + inner ℝ e T ≠ 0) (hb : ‖b‖ ≤ 1) :
    ‖√(1 - ‖b‖ ^ 2) • T + transport e T b‖ = 1 := by
  set l := inner ℝ T b / (1 + inner ℝ e T) with hl
  have hl' : l * (1 + inner ℝ e T) = inner ℝ T b := div_mul_cancel₀ _ hc
  have hsum : ‖e + T‖ ^ 2 = 2 * (1 + inner ℝ e T) := by
    rw [norm_add_sq_real, he, hT]
    ring
  have hbs : inner ℝ b (e + T) = inner ℝ T b := by
    rw [inner_add_right, real_inner_comm e, heb, zero_add, real_inner_comm]
  have htr : transport e T b = b - l • (e + T) := rfl
  have h1 : ‖transport e T b‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [htr, norm_sub_sq_real, real_inner_smul_right, hbs, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hsum, ← hl']
    ring
  have h2 : inner ℝ T (transport e T b) = 0 := by
    rw [htr, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_comm e T,
      real_inner_self_eq_norm_sq, hT, ← hl']
    ring
  have h0 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h3 : ‖√(1 - ‖b‖ ^ 2) • T + transport e T b‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, real_inner_smul_left, h2, h1, norm_smul, hT, mul_one,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

/-! ## The scalar factors -/

/-- The reciprocal of the norm of the prediction, as a function of `t = s²`. -/
@[expose] noncomputable def gfun (N : ℝ → ℝ) (q t : ℝ) : ℝ := (√(N t ^ 2 + t * q))⁻¹

/-- The first coordinate of the normalized prediction. -/
@[expose] noncomputable def cfun (N : ℝ → ℝ) (q t : ℝ) : ℝ := √(1 - t * gfun N q t ^ 2 * q)

/-- The coefficient of `w` in the fine chart coordinate. Here `q = ‖w‖²`, `r = ‖y‖²` and
`p = ⟨w, y⟩`. -/
@[expose] noncomputable def bfun (N : ℝ → ℝ) (q r p t : ℝ) : ℝ :=
  gfun N q t * (√(1 - t * r) - t * gfun N q t * p / (1 + cfun N q t))

/-- The first coordinate of the fine spin. -/
@[expose] noncomputable def hfun (N : ℝ → ℝ) (q r p t : ℝ) : ℝ :=
  √(1 - t * r) * cfun N q t - gfun N q t * t * p

section Smooth

variable {N : ℝ → ℝ} {n : WithTop ℕ∞} (hN : ContDiffAt ℝ n N 0) (h0 : N 0 = 1) (q r p : ℝ)
include hN h0

theorem contDiffAt_gfun : ContDiffAt ℝ n (gfun N q) 0 := by
  have h1 : N 0 ^ 2 + 0 * q = 1 := by rw [h0]; ring
  have h2 : ContDiffAt ℝ n (fun t => N t ^ 2 + t * q) 0 :=
    (hN.pow 2).add (contDiffAt_id.mul contDiffAt_const)
  refine (h2.sqrt (h1 ▸ one_ne_zero)).inv ?_
  rw [h1, Real.sqrt_one]
  exact one_ne_zero

omit hN in
theorem gfun_zero : gfun N q 0 = 1 := by
  simp [gfun, h0]

theorem contDiffAt_cfun : ContDiffAt ℝ n (cfun N q) 0 := by
  have h1 : 1 - 0 * gfun N q 0 ^ 2 * q = 1 := by ring
  refine ContDiffAt.sqrt ?_ (by rw [h1]; exact one_ne_zero)
  exact contDiffAt_const.sub
    ((contDiffAt_id.mul ((contDiffAt_gfun hN h0 q).pow 2)).mul contDiffAt_const)

omit hN h0 in
theorem cfun_zero : cfun N q 0 = 1 := by
  simp [cfun]

omit hN h0 in
private theorem contDiffAt_root : ContDiffAt ℝ n (fun t : ℝ => √(1 - t * r)) 0 :=
  (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).sqrt (by simp)

theorem contDiffAt_bfun : ContDiffAt ℝ n (bfun N q r p) 0 := by
  have hg := contDiffAt_gfun hN h0 q
  refine hg.mul ((contDiffAt_root r).sub ?_)
  refine ((contDiffAt_id.mul hg).mul contDiffAt_const).div
    (contDiffAt_const.add (contDiffAt_cfun hN h0 q)) ?_
  rw [cfun_zero]
  norm_num

theorem contDiffAt_hfun : ContDiffAt ℝ n (hfun N q r p) 0 :=
  ((contDiffAt_root r).mul (contDiffAt_cfun hN h0 q)).sub
    (((contDiffAt_gfun hN h0 q).mul contDiffAt_id).mul contDiffAt_const)

end Smooth

/-- The exact change at one site. -/
theorem spin_change (N : ℝ → ℝ) (w y : Amb d) (s : ℝ)
    (hN : 0 < N (s ^ 2)) (hy : ‖s • y‖ ≤ 1)
    (hh : 0 ≤ hfun N (‖w‖ ^ 2) (‖y‖ ^ 2) (inner ℝ w y) (s ^ 2)) :
    spinAt (hat (N (s ^ 2) • pole d + s • transverse d w))
        (fun a => transport (pole d) (hat (N (s ^ 2) • pole d + s • transverse d w))
          (transverse d a)) (s • y) =
      driftChart (s • (y + bfun N (‖w‖ ^ 2) (‖y‖ ^ 2) (inner ℝ w y) (s ^ 2) • w)) := by
  set q := ‖w‖ ^ 2 with hq
  set r := ‖y‖ ^ 2 with hr
  set p := inner ℝ w y with hp
  set t := s ^ 2 with ht
  set g := gfun N q t with hg
  set c := cfun N q t with hc
  have hD : 0 < N t ^ 2 + t * q := by
    have : 0 ≤ t * q := mul_nonneg (sq_nonneg s) (sq_nonneg _)
    have : 0 < N t ^ 2 := pow_pos hN 2
    linarith
  have hg0 : 0 < g := inv_pos.2 (Real.sqrt_pos.2 hD)
  have hg2 : g ^ 2 * (N t ^ 2 + t * q) = 1 := by
    rw [hg, gfun, inv_pow, Real.sq_sqrt hD.le, inv_mul_cancel₀ hD.ne']
  have hsw : s • transverse d w = transverse d (s • w) := (map_smul _ _ _).symm
  have hnorm : ‖N t • pole d + s • transverse d w‖ = √(N t ^ 2 + t * q) := by
    have h := norm_sq_pole_add (N t) (s • w)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← ht, ← hq, ← hsw] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  set T := hat (N t • pole d + s • transverse d w) with hTdef
  have hT : T = (g * N t) • pole d + (g * s) • transverse d w := by
    rw [hTdef, hat, hnorm, ← gfun, ← hg, smul_add, smul_smul, smul_smul]
  have hcN : c = g * N t := by
    have h : 1 - t * g ^ 2 * q = (g * N t) ^ 2 := by
      linear_combination -hg2
    rw [hc, cfun, ← hg, h, Real.sqrt_sq (mul_nonneg hg0.le hN.le)]
  have hc0 : 0 < c := hcN ▸ mul_pos hg0 hN
  have heT : inner ℝ (pole d) T = c := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_pole_pole,
      inner_pole_tr, hcN]
    ring
  have hTa : inner ℝ T (transverse d (s • y)) = g * t * p := by
    rw [hT, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_pole_tr,
      inner_transverse, real_inner_smul_right, ← hp, ht]
    ring
  have hT1 : ‖T‖ = 1 := by
    rw [hTdef, hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    rw [hnorm]
    exact (Real.sqrt_pos.2 hD).ne'
  have hay : ‖s • y‖ ^ 2 = t * r := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hunit : ‖√(1 - ‖s • y‖ ^ 2) • T +
      transport (pole d) T (transverse d (s • y))‖ = 1 := by
    have h := norm_sqrt_add_transport (e := pole d) (T := T) (b := transverse d (s • y))
      (norm_pole d) hT1 (inner_pole_tr _) (by rw [heT]; positivity)
      (by rwa [norm_transverse])
    rwa [norm_transverse] at h
  set b := bfun N q r p t with hb
  set h := hfun N q r p t with hhdef
  have key : √(1 - ‖s • y‖ ^ 2) • T + transport (pole d) T (transverse d (s • y)) =
      h • pole d + transverse d (s • (y + b • w)) := by
    have hbb : b = g * (√(1 - t * r) - t * g * p / (1 + c)) := rfl
    have hhh : h = √(1 - t * r) * c - g * t * p := rfl
    have h1c : (1 : ℝ) + c ≠ 0 := by positivity
    rw [transport, heT, hTa, hay, hhh, hbb, hT, ← hcN]
    have hsy : transverse d (s • (y + (g * (√(1 - t * r) - t * g * p / (1 + c))) • w)) =
        s • transverse d y +
          (s * (g * (√(1 - t * r) - t * g * p / (1 + c)))) • transverse d w := by
      rw [map_smul, map_add, map_smul, smul_add, smul_smul]
    rw [hsy, map_smul]
    match_scalars
    · field_simp
      ring
    · ring
    · field_simp
  change √(1 - ‖s • y‖ ^ 2) • T + transport (pole d) T (transverse d (s • y)) = _
  rw [key] at hunit ⊢
  exact eq_driftChart hh hunit

/-- The second order expansion of `β`. Only the first two coefficients of the reciprocal norm
enter as unknown numbers. -/
theorem jet_beta {N : ℝ → ℝ} (hN : ContDiffAt ℝ 3 N 0) (h0 : N 0 = 1) (q r p : ℝ) :
    Jet2 (bfun N q r p) 1 (deriv (gfun N q) 0 - r / 2 - p / 2)
      (iteratedDeriv 2 (gfun N q) 0 / 2 - deriv (gfun N q) 0 * (r / 2 + p) - r ^ 2 / 8 -
        p * q / 8) := by
  set g1 := deriv (gfun N q) 0 with hg1
  set g2 := iteratedDeriv 2 (gfun N q) 0 / 2 with hg2
  have hg : Jet2 (gfun N q) 1 g1 g2 := by
    have := Jet2.of_contDiffAt (contDiffAt_gfun hN h0 q)
    rwa [gfun_zero h0] at this
  -- the root
  have hS : Jet2 (fun t : ℝ => √(1 - t * r)) 1 (-r / 2) (-r ^ 2 / 8) := by
    have hk : Jet2 (fun t : ℝ => -r * t) 0 (-r) 0 := by
      have := (Jet2.id).const_mul (-r)
      simpa only [mul_zero, mul_one] using this
    have := Jet2.sqrt_one_add hk (contDiffAt_const.mul contDiffAt_id)
    have e1 : (0 : ℝ) / 2 - (-r) ^ 2 / 8 = -r ^ 2 / 8 := by ring
    rw [e1] at this
    refine this.congr fun t => ?_
    rw [neg_mul, ← sub_eq_add_neg, mul_comm]
  -- the first coordinate of the prediction
  have hgg := hg.mul hg
  have htg : Jet2 (fun t => t * gfun N q t ^ 2 * -q) 0 (-q) (-(2 * g1 * q)) := by
    have := (Jet2.id.mul hgg).mul (Jet2.const (-q))
    have e : Jet2 (fun t => t * gfun N q t ^ 2 * -q) (0 * (1 * 1) * -q)
        (0 * (1 * 1) * 0 + (0 * (1 * g1 + g1 * 1) + 1 * (1 * 1)) * -q)
        (0 * (1 * 1) * 0 + (0 * (1 * g1 + g1 * 1) + 1 * (1 * 1)) * 0 +
          (0 * (1 * g2 + g1 * g1 + g2 * 1) + 1 * (1 * g1 + g1 * 1) + 0 * (1 * 1)) * -q) :=
      this.congr fun t => by rw [sq]
    convert e using 1 <;> ring
  have hC : Jet2 (cfun N q) 1 (-q / 2) (-(2 * g1 * q) / 2 - (-q) ^ 2 / 8) := by
    have hk : ContDiffAt ℝ 3 (fun t => t * gfun N q t ^ 2 * -q) 0 :=
      (contDiffAt_id.mul ((contDiffAt_gfun hN h0 q).pow 2)).mul contDiffAt_const
    refine (Jet2.sqrt_one_add htg hk).congr fun t => ?_
    rw [cfun, mul_neg, ← sub_eq_add_neg]
  -- the reciprocal
  set R : ℝ → ℝ := fun t => (1 + cfun N q t)⁻¹ with hRdef
  have hden : (1 : ℝ) + cfun N q 0 ≠ 0 := by
    rw [cfun_zero]
    norm_num
  have hRs : ContDiffAt ℝ 3 R 0 :=
    (contDiffAt_const.add (contDiffAt_cfun hN h0 q)).inv hden
  have hR := Jet2.of_contDiffAt hRs
  have hR0 : R 0 = 1 / 2 := by
    rw [hRdef]
    simp only [cfun_zero]
    norm_num
  have hR1 : deriv R 0 = q / 8 := by
    have hone : Jet2 (fun t => (1 + cfun N q t) * R t) 1 0 0 := by
      refine (Jet2.const 1).congr' ?_
      have : ∀ᶠ t in 𝓝 0, (1 : ℝ) + cfun N q t ≠ 0 :=
        (continuousAt_const.add (contDiffAt_cfun (n := 0)
          (hN.of_le (by simp)) h0 q).continuousAt).eventually_ne hden
      filter_upwards [this] with t ht using mul_inv_cancel₀ ht
    obtain ⟨-, e1, -⟩ := (((Jet2.const 1).add hC).mul hR).unique hone
    rw [hR0] at e1
    linarith
  rw [hR0, hR1] at hR
  -- assembly
  have htgR := (Jet2.id.mul hg).mul hR
  have htgRp := htgR.mul (Jet2.const p)
  have hfin := hg.mul (hS.sub htgRp)
  have e : Jet2 (bfun N q r p)
      (1 * (1 - 0 * 1 * (1 / 2) * p))
      (1 * (-r / 2 - (0 * 1 * (1 / 2) * 0 + (0 * 1 * (q / 8) + (0 * g1 + 1 * 1) * (1 / 2)) * p)) +
        g1 * (1 - 0 * 1 * (1 / 2) * p))
      (1 * (-r ^ 2 / 8 - (0 * 1 * (1 / 2) * 0 + (0 * 1 * (q / 8) + (0 * g1 + 1 * 1) * (1 / 2)) * 0 +
          (0 * 1 * (iteratedDeriv 2 R 0 / 2) + (0 * g1 + 1 * 1) * (q / 8) +
            (0 * g2 + 1 * g1 + 0 * 1) * (1 / 2)) * p)) +
        g1 * (-r / 2 - (0 * 1 * (1 / 2) * 0 + (0 * 1 * (q / 8) + (0 * g1 + 1 * 1) * (1 / 2)) * p)) +
        g2 * (1 - 0 * 1 * (1 / 2) * p)) :=
    hfin.congr fun t => by
      simp only [bfun, hRdef, div_eq_mul_inv]
      ring
  convert e using 1 <;> ring

end SigmaModel.RegularChartIdentity

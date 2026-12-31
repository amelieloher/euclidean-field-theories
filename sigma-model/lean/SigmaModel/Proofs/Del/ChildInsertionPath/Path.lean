module

public import SigmaModel.Defs.Del.Path
public import SigmaModel.Proofs.Del.ChildInsertionPath.Family

/-!
# The energy along the path, P2:L4026–4045

Along the two short segments the energy changes by `O(1/s)`: at the fine end by a crude force
bound, at the coarse end by the convexity of the quadratic part and the force of the remainder.
Along the family of exact profiles the energy is `4π` above the flattened field up to the error
of the profile.
-/

public section

namespace SigmaModel.DelChildInsertionPath

open Compact Del

variable {c : Consts} {s : ℝ} {g : Grid} {φ ψ : ℝ → ℝ} {frame : Sph 3 → Sph 3}
  {U : Config g.X 3 → ℝ} {K : Matrix g.X g.X ℝ} {Sstar : Config g.Y 3 → Config g.X 3}
  {p : g.Y} {b : Sph 3} {X T X' : Config g.X 3} {Z : ℝ → Config g.X 3}

section

variable (hc : c.Good) (hL : Large c s)
include hc hL

/-- The flattened square has `O(s²)` sites. -/
theorem card_omega_le :
    ((Compact.ball (refineCorner g p) (radO c s)).card : ℝ) ≤ c.kO * s ^ 2 := by
  have h1 := card_ball_le (refineCorner g p) (radO c s)
  have h2 := (radO_bounds hc hL).2
  have h3 : (2 * radO c s + 1 : ℝ) ≤ 13 * c.L * c.D * s := by
    have h4 := Ld_large hc hL
    have h5 := d_large hc hL
    have e : 13 * c.L * c.D * s = 13 * (c.L * c.D * s) := by ring
    linarith
  have h6 : ((Compact.ball (refineCorner g p) (radO c s)).card : ℝ) ≤
      (2 * radO c s + 1 : ℝ) ^ 2 := by exact_mod_cast h1
  refine h6.trans ((pow_le_pow_left₀ (by positivity) h3 2).trans_eq ?_)
  unfold Consts.kO
  ring

/-- The weighted oscillation of a field with small chords about a site of the flattened
square. -/
theorem osc_bound (hd : Data c s g φ ψ frame U K Sstar) (z : g.X → Amb 3)
    (hz : ∀ x, ‖z x‖ ≤ 1)
    (hzb : ∀ e : Bond g.fine, Near (refineCorner g p) (radB c s) e.1 →
      Near (refineCorner g p) (radB c s) e.tip → ‖z e.tip - z e.1‖ ≤ c.kc / s)
    (x : g.X) (hx : Near (refineCorner g p) (radO c s) x) {a : ℝ} (ha : 0 < a)
    (hac : c.csp / 16 ≤ a) :
    ∑ y, Real.exp (-(2 * a) * siteDist x y) * ‖z y - z x‖ ≤
      expMass a * ((c.kc / a + 1) / s) := by
  have hs := scale_pos hc hL
  have hRB := radB_lt hc hL hd
  have hkc : 0 ≤ c.kc := by linarith [(k_facts hc).2.2.2.2.2.2.2]
  have hu : 0 ≤ c.kc / s := div_nonneg hkc hs.le
  have hOB : radO c s + Nat.floor s ≤ radB c s := by
    have h1 := (radO_bounds hc hL).2
    have h2 := (radB_bounds hc hL).1
    have h3 := Nat.floor_le hs.le
    have h4 := Ld_large hc hL
    have h5 : s ≤ c.D * s := le_mul_of_one_le_left hs.le hc.D
    have h6 := d_large hc hL
    have key : ((radO c s + Nat.floor s : ℕ) : ℝ) ≤ radB c s := by
      push_cast
      linarith
    exact_mod_cast key
  refine (sum_osc_le ha x (fun y => ‖z y - z x‖) (c.kc / s) s hu (fun y => ?_)
    (fun y hy => ?_)).trans (mul_le_mul_of_nonneg_left ?_ (expMass_nonneg a))
  · exact (norm_sub_le _ _).trans (by linarith [hz x, hz y])
  · have h1 := near_of_siteDist_le (x := x) (y := y) (ρ := Nat.floor s) (Nat.le_floor hy)
    rw [norm_sub_rev]
    exact walk_near z (refineCorner g p) (radB c s) (by omega) _ hzb x y
      (near_mono hx (by omega)) (near_mono (near_trans hx h1) hOB)
  · have h1 : 2 * Real.exp (-a * s) ≤ 1 / s := by
      have h2 : Real.exp (-a * s) ≤ Real.exp (-(c.csp / 16) * s) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right hac hs.le
        linarith
      have h3 := hL.tail
      rw [le_div_iff₀ hs]
      have h4 := mul_le_mul_of_nonneg_left h2 hs.le
      nlinarith
    have e : (c.kc / a + 1) / s = c.kc / s / a + 1 / s := by
      field_simp
    rw [e]
    linarith

end

/-- A normalised segment changes each chord by at most eight times the displacement. -/
private theorem chord_nlerp_le {R : ℕ} [NeZero R] {q₀ q₁ : Config (Site R R) 3} {ε : ℝ}
    (hε : ε ≤ 1) (h : ∀ x, ‖(q₁ x : Amb 3) - q₀ x‖ ≤ ε) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (e : Bond R) :
    chord (nlerp q₀ q₁ t) e ≤ chord q₀ e + 8 * ε := by
  unfold chord
  have k1 := norm_nlerp_sub_left hε h ht e.1
  have k2 := norm_nlerp_sub_left hε h ht e.tip
  rw [norm_sub_rev] at k2
  have a1 := norm_sub_le_norm_sub_add_norm_sub (nlerp q₀ q₁ t e.1 : Amb 3) (q₀ e.1 : Amb 3)
    (nlerp q₀ q₁ t e.tip : Amb 3)
  have a2 := norm_sub_le_norm_sub_add_norm_sub (q₀ e.1 : Amb 3) (q₀ e.tip : Amb 3)
    (nlerp q₀ q₁ t e.tip : Amb 3)
  linarith

section

variable (hc : c.Good) (hL : Large c s) (hfam : Family c s g U p b X T X' Z)
include hc hL hfam

omit hfam in
private theorem eps_facts :
    c.k3 / s ^ 3 ≤ 1 ∧ 10 * (c.k3 / s ^ 3) ≤ 1 / s ∧ 0 ≤ c.k3 / s ^ 3 ∧ c.k2 / s ≤ 1 ∧
      0 ≤ c.k2 / s := by
  have hs := scale_pos hc hL
  have h1 : 10 * c.k3 ≤ s := by
    have := hL.big
    have := hc.D
    linarith
  have h2 : 1 ≤ s := by linarith [hL.hundred]
  have h3 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
  have h4 : 10 * (c.k3 / s ^ 3) ≤ 1 / s := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]
  have h5 : 0 ≤ c.k3 / s ^ 3 := div_nonneg (k_facts hc).2.2.2.1 (by positivity)
  have h6 : 1 / s ≤ 1 := (div_le_one hs).mpr h2
  refine ⟨by linarith, h4, h5, (div_le_one hs).mpr hL.k2, div_nonneg ?_ hs.le⟩
  linarith [(k_facts hc).2.2.2.2.1]

private theorem tame_first (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tame c s g p X (nlerp T (Z 0) t) := by
  have hs := scale_pos hc hL
  obtain ⟨h1, h2, h3, -, -⟩ := eps_facts hc hL
  have z0 := hfam.tame 0 (Set.left_mem_Icc.mpr zero_le_one)
  refine ⟨fun x hx => ?_, fun e e1 e2 => ?_⟩
  · have e' : T x = Z 0 x := by rw [hfam.tameT.off x hx, z0.off x hx]
    rw [nlerp_of_eq h1 hfam.start t e', hfam.tameT.off x hx]
  · refine (chord_nlerp_le h1 hfam.start ht e).trans ?_
    have h4 := hfam.chordT e e1 e2
    have h5 : c.kp / s + 1 / s ≤ c.kc / s := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hs.le
      have h6 := (k_facts hc).2.2.2.2.1
      unfold Consts.kp Consts.kc
      linarith
    linarith

private theorem tame_last (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tame c s g p X (nlerp (Z 1) X' t) := by
  have hs := scale_pos hc hL
  obtain ⟨-, -, -, h1, h2⟩ := eps_facts hc hL
  have z1 := hfam.tame 1 (Set.right_mem_Icc.mpr zero_le_one)
  refine ⟨fun x hx => ?_, fun e e1 e2 => ?_⟩
  · have e' : Z 1 x = X' x := by rw [z1.off x hx, hfam.tameX'.off x hx]
    rw [nlerp_of_eq h1 hfam.finish t e', z1.off x hx]
  · refine (chord_nlerp_le h1 hfam.finish ht e).trans ?_
    have h4 := hfam.chordZ 1 (Set.right_mem_Icc.mpr zero_le_one) e e1 e2
    have h5 : c.kp / s + 8 * (c.k2 / s) ≤ c.kc / s := by
      rw [← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hs.le
      unfold Consts.kp Consts.kc
      linarith
    linarith

variable (hd : Data c s g φ ψ frame U K Sstar) (hX : Ecut c.tests.rate X < 3 * c.tests.T)
include hd hX

/-- The energy on the first segment, P2:L4026–4030. -/
private theorem energy_first (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    spinEnergy c.tests U (nlerp T (Z 0) t) ≤ spinEnergy c.tests U T + c.eps := by
  have hs := scale_pos hc hL
  obtain ⟨h1, -, h3, -, -⟩ := eps_facts hc hL
  have z0 := hfam.tame 0 (Set.left_mem_Icc.mpr zero_le_one)
  have tame := tame_first hc hL hfam
  have hseg : Segment K U c.tests.τ T (Z 0) (Compact.ball (refineCorner g p) (radO c s))
      (c.k3 / s ^ 3) c.M4 :=
    { small := h1
      eps_nonneg := h3
      close := hfam.start
      off := fun x hx => by
        rw [mem_ball_iff] at hx
        rw [hfam.tameT.off x hx, z0.off x hx]
      chart := fun t ht => (tame t ht).mem_chart hc hL hd hX
      smooth := hd.smooth
      grad_nonneg := hc.M4
      force := fun t ht x _ v hv => hd.crude _ ((tame t ht).mem_chart hc hL hd hX) x v hv }
  have h4 := (le_abs_self _).trans (hseg.energy_sub_le hd.kern ht)
  have h5 := (tame t ht).V_eq hc hL hfam.tameT
  have h6 : ((Compact.ball (refineCorner g p) (radO c s)).card : ℝ) *
      ((c.S + c.M4) * (4 * (c.k3 / s ^ 3))) ≤ c.eps := by
    have h7 : 0 ≤ (c.S + c.M4) * (4 * (c.k3 / s ^ 3)) := by
      have := hc.S
      have := hc.M4
      positivity
    refine (mul_le_mul_of_nonneg_right (card_omega_le hc hL) h7).trans
      (le_trans (le_of_eq ?_) hL.budget1)
    unfold Consts.e1
    field_simp
  unfold spinEnergy
  linarith

/-- The energy on the last segment, P2:L4042–4045. -/
private theorem energy_last (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    spinEnergy c.tests U (nlerp (Z 1) X' t) ≤
      (1 - t) * spinEnergy c.tests U (Z 1) + t * spinEnergy c.tests U X' + c.eps := by
  have hs := scale_pos hc hL
  obtain ⟨-, -, -, h1, h3⟩ := eps_facts hc hL
  have z1 := hfam.tame 1 (Set.right_mem_Icc.mpr zero_le_one)
  have tame := tame_last hc hL hfam
  have hkc : 0 ≤ c.kc := by linarith [(k_facts hc).2.2.2.2.2.2.2]
  have hcsp := hc.csp
  have hkf : 0 ≤ c.kf := by
    have := expMass_nonneg (c.csp / 16)
    unfold Consts.kf
    positivity
  have hkK : 0 ≤ c.kK := by
    have := expMass_nonneg c.csp
    have := hc.B
    unfold Consts.kK
    positivity
  have unit (q : Config g.X 3) (x : g.X) : ‖(q x : Amb 3)‖ ≤ 1 :=
    (norm_eq_of_mem_sphere (q x)).le
  have force (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : g.X)
      (hx : x ∈ Compact.ball (refineCorner g p) (radO c s)) (v : Amb 3) (hv : ‖v‖ ≤ 1) :
      |jet (remainder K U) (nlerp (Z 1) X' t) ![x] ![v]| ≤ c.Cf * (c.kf / s) ^ 3 := by
    rw [mem_ball_iff] at hx
    refine (hd.force _ ((tame t ht).mem_chart hc hL hd hX) x v hv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun y _ =>
        mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) ?_ 3) hc.Cf)
    have h := osc_bound hc hL hd (fun y => (nlerp (Z 1) X' t y : Amb 3)) (unit _)
      (fun e e1 e2 => by
        rw [norm_sub_rev]
        exact (tame t ht).chords e e1 e2) x hx (a := c.csp / 16) (by positivity) le_rfl
    rw [show 2 * (c.csp / 16) = c.csp / 8 by ring] at h
    refine h.trans_eq ?_
    unfold Consts.kf
    ring
  have hg : 0 ≤ c.Cf * (c.kf / s) ^ 3 := mul_nonneg hc.Cf (pow_nonneg (div_nonneg hkf hs.le) 3)
  have hseg : Segment K U c.tests.τ (Z 1) X' (Compact.ball (refineCorner g p) (radO c s))
      (c.k2 / s) (c.Cf * (c.kf / s) ^ 3) :=
    { small := h1
      eps_nonneg := h3
      close := hfam.finish
      off := fun x hx => by
        rw [mem_ball_iff] at hx
        rw [z1.off x hx, hfam.tameX'.off x hx]
      chart := fun t ht => (tame t ht).mem_chart hc hL hd hX
      smooth := hd.smooth
      grad_nonneg := hg
      force := force }
  have kernel (x : g.X) (hx : x ∈ Compact.ball (refineCorner g p) (radO c s)) :
      ‖kernelAt K (fun y => lineAt (Z 1 y : Amb 3) (X' y) t) x‖ ≤ c.kK / s := by
    rw [mem_ball_iff] at hx
    set z : g.X → Amb 3 := fun y => lineAt (Z 1 y : Amb 3) (X' y) t with hz
    have hz1 (y : g.X) : ‖z y‖ ≤ 1 :=
      norm_lineAt_le (norm_eq_of_mem_sphere (Z 1 y)) (norm_eq_of_mem_sphere (X' y)) ht
    have hzb (e : Bond g.fine) (e1 : Near (refineCorner g p) (radB c s) e.1)
        (e2 : Near (refineCorner g p) (radB c s) e.tip) : ‖z e.tip - z e.1‖ ≤ c.kc / s := by
      have k1 := hfam.chordZ 1 (Set.right_mem_Icc.mpr zero_le_one) e e1 e2
      have k2 := hfam.tameX'.chords e e1 e2
      have k3 : c.kp / s ≤ c.kc / s :=
        div_le_div_of_nonneg_right (k_facts hc).2.2.2.2.2.2.1 hs.le
      unfold chord at k1 k2
      rw [norm_sub_rev] at k1 k2
      have e' : z e.tip - z e.1 = (1 - t) • ((Z 1 e.tip : Amb 3) - Z 1 e.1) +
          t • ((X' e.tip : Amb 3) - X' e.1) := by
        simp only [hz, lineAt]
        module
      rw [e']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      have a1 := mul_le_mul_of_nonneg_left (k1.trans k3) (by linarith [ht.2] : 0 ≤ 1 - t)
      have a2 := mul_le_mul_of_nonneg_left k2 ht.1
      linarith
    have e : kernelAt K z x = ∑ y, K x y • (z y - z x) := by
      unfold kernelAt
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd.kern.row, zero_smul,
        sub_zero]
    rw [e]
    have key (y : g.X) : ‖K x y • (z y - z x)‖ ≤
        c.B * (Real.exp (-(2 * c.csp) * siteDist x y) * ‖z y - z x‖) := by
      rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [show -(2 * c.csp) = -2 * c.csp by ring]
      exact hd.decay x y
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => key y).trans ?_)
    rw [← Finset.mul_sum]
    have h := osc_bound hc hL hd z hz1 hzb x hx hcsp (by linarith)
    refine (mul_le_mul_of_nonneg_left h hc.B.le).trans_eq ?_
    unfold Consts.kK
    ring
  have h4 := hseg.energy_le_convex hd.kern ht (div_nonneg hkK hs.le) kernel
  have h5 := (tame t ht).V_eq hc hL z1
  have h6 := hfam.tameX'.V_eq hc hL z1
  have h7 : ((Compact.ball (refineCorner g p) (radO c s)).card : ℝ) *
      (c.kK / s * (c.k2 / s) ^ 2 + c.S / 2 * (c.k2 / s) ^ 4 +
        c.Cf * (c.kf / s) ^ 3 * (4 * (c.k2 / s))) ≤ c.eps := by
    have hS := hc.S
    have hCf := hc.Cf
    have hk2 : 0 ≤ c.k2 := by linarith [(k_facts hc).2.2.2.2.1]
    have h8 : 0 ≤ c.kK / s * (c.k2 / s) ^ 2 + c.S / 2 * (c.k2 / s) ^ 4 +
        c.Cf * (c.kf / s) ^ 3 * (4 * (c.k2 / s)) := by positivity
    refine (mul_le_mul_of_nonneg_right (card_omega_le hc hL) h8).trans (le_trans ?_ hL.budget3)
    have h9 : 1 / s ^ 2 ≤ 1 / s :=
      div_le_div_of_nonneg_left zero_le_one hs
        (le_self_pow₀ (by linarith [hL.hundred]) two_ne_zero)
    have hkO : 0 ≤ c.kO := sq_nonneg _
    have e : c.kO * s ^ 2 * (c.kK / s * (c.k2 / s) ^ 2 + c.S / 2 * (c.k2 / s) ^ 4 +
        c.Cf * (c.kf / s) ^ 3 * (4 * (c.k2 / s))) =
        c.kO * (c.kK * c.k2 ^ 2) * (1 / s) +
          c.kO * (c.S / 2 * c.k2 ^ 4 + 4 * c.Cf * c.kf ^ 3 * c.k2) * (1 / s ^ 2) := by
      field_simp
      ring
    have e' : c.e3 / s = c.kO * (c.kK * c.k2 ^ 2) * (1 / s) +
        c.kO * (c.S / 2 * c.k2 ^ 4 + 4 * c.Cf * c.kf ^ 3 * c.k2) * (1 / s) := by
      unfold Consts.e3
      ring
    rw [e, e']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h9 (by positivity))
  unfold spinEnergy
  rw [h5, h6]
  linear_combination h4 + h7

/-- Along the family the energy is `4π` above the flattened field, P2:L4031–4040. -/
private theorem energy_family (q : Config g.X 3) (hq : Tame c s g p X q)
    (hqb : ∀ x, Near (refineCorner g p) (radO c s) x → q x = b) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |spinEnergy c.tests U (Z t) - spinEnergy c.tests U q - 4 * Real.pi| ≤ c.eps / 2 := by
  have hs := scale_pos hc hL
  obtain ⟨w, hw⟩ := hfam.exact t ht
  have hz := hfam.tame t ht
  have hτ := hc.τ
  have hθτ : c.theta ≤ c.tests.τ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ1 : c.theta ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hθδ : c.theta ≤ c.tests.δ := (min_le_right _ _).trans (min_le_left _ _)
  have hθ0 : 0 ≤ c.theta := by
    have := hc.chordε
    have := hc.δ
    exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  have const_chord (e : Bond g.fine) : chord (fun _ : g.X => b) e = 0 := by
    unfold chord
    rw [sub_self, norm_zero]
  have hwchart : w ∈ Compact.chart c.tests.τ := fun e => by
    have := hw.chords e
    linarith
  have hbchart : (fun _ : g.X => b) ∈ Compact.chart c.tests.τ := fun e => by
    rw [const_chord]
    exact hτ
  set σ : ℕ := Nat.floor (c.L * c.D * s) with hσ
  have hLd0 : 0 ≤ c.L * c.D * s := by
    have := Ld_large hc hL
    have := d_large hc hL
    linarith
  have hsLd : s ≤ c.L * c.D * s := by
    refine le_mul_of_one_le_left hs.le (one_le_mul_of_one_le_of_one_le ?_ hc.D)
    have := hc.L
    exact_mod_cast (by omega : 1 ≤ c.L)
  have hσ0 : c.s₀ ≤ σ := Nat.le_floor (hL.s0.trans hsLd)
  have hAσ : radA c s + σ ≤ radO c s := by
    have h1 := (radA_bounds hc hL).2
    have h2 := (radO_bounds hc hL).1
    have h3 := Nat.floor_le hLd0
    have h4 := Ld_large hc hL
    have h5 := d_large hc hL
    have key : ((radA c s + σ : ℕ) : ℝ) ≤ radO c s := by
      rw [hσ]
      push_cast
      linarith
    exact_mod_cast key
  set A := Compact.ball (refineCorner g p) (radA c s) with hA
  have hnb (x : g.X) (hx : x ∈ Compact.neighbourhood A σ) :
      Near (refineCorner g p) (radO c s) x := by
    simp only [Compact.neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [hA, mem_ball_iff] at hy
    have h1 := near_symm (near_of_siteDist_le hxy)
    exact near_mono (near_trans hy h1) hAσ
  have inc := increment_near hd.incr A σ hσ0 (q₀ := q) (q₁ := Z t) (v₀ := fun _ => b)
    (v₁ := w) (hq.mem_chart hc hL hd hX) (hz.mem_chart hc hL hd hX) hbchart hwchart
    (fun x hx => by
      rw [hA, mem_ball_iff] at hx
      by_cases hn : Near (refineCorner g p) (radO c s) x
      · rw [hqb x hn, ← hw.inner x hn, hw.far x hx]
      · rw [hq.off x hn, hz.off x hn])
    (fun x hx => by
      rw [hA, mem_ball_iff] at hx
      exact (hw.far x hx).symm)
    (fun x hx => hqb x (hnb x hx))
    (fun x hx => (hw.inner x (hnb x hx)).symm)
  have err : (A.card : ℝ) * Real.exp (-c.η * σ) ≤ c.eps / 4 := by
    refine le_trans ?_ hL.incr
    have h1 : (A.card : ℝ) ≤ 64 * (c.L * c.D * s) ^ 2 := by
      have h2 := card_ball_le (refineCorner g p) (radA c s)
      have h3 : (A.card : ℝ) ≤ (2 * radA c s + 1 : ℝ) ^ 2 := by exact_mod_cast h2
      have h4 : (2 * radA c s + 1 : ℝ) ≤ 8 * (c.L * c.D * s) := by
        have h5 := (radA_bounds hc hL).2
        have h6 := Ld_large hc hL
        have h7 := d_large hc hL
        linarith
      exact h3.trans ((pow_le_pow_left₀ (by positivity) h4 2).trans_eq (by ring))
    have h8 : Real.exp (-c.η * σ) ≤ Real.exp c.η * Real.exp (-c.η * s) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h9 := Nat.lt_floor_add_one (c.L * c.D * s)
      rw [← hσ] at h9
      have h10 := mul_le_mul_of_nonneg_left (show s ≤ σ + 1 by linarith) hc.η.le
      linarith
    refine (mul_le_mul h1 h8 (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    unfold Consts.errInc
    ring
  have hVz := hz.V_eq hc hL hq
  have hVw : c.tests.V w = c.tests.V (fun _ : g.X => b) := by
    refine V_eq_of_small c.tests hc.δ Finset.univ
      (fun x hx => (hx (Finset.mem_univ x)).elim) hθ1 hθδ fun e _ => ⟨hw.chords e, ?_⟩
    rw [const_chord]
    exact hθ0
  have h1 := abs_le.mp (inc.trans err)
  have h2 := abs_le.mp hw.energy
  unfold spinEnergy at h2 ⊢
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The path between the two insertions, P2:L4024–4045. -/
theorem ballPath :
    Del.BallPath c.tests (Compact.ball (refineCorner g p) (radP c s)) ∅ U ψ c.D s frame c.eps
      (min (c.tests.τ / 8) (c.tests.ε / 4)) (3 * c.arc) 3 T X' := by
  have hs := scale_pos hc hL
  obtain ⟨h1, -, h3, h4, h5⟩ := eps_facts hc hL
  have z0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have z1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
  have t1 := tame_first hc hL hfam
  have t3 := tame_last hc hL hfam
  have e1 := energy_first hc hL hfam hd hX
  have e3 := energy_last hc hL hfam hd hX
  have heps := hc.eps
  have hspeed : 4 ≤ c.arc / 2 ∧ 0 < c.arc := by
    have h6 : 28 ≤ c.speed := by
      have h7 : 0 ≤ c.D := by linarith [hc.D]
      have h8 := hc.A
      have h9 : 0 ≤ c.A * (12 * (c.L : ℝ) ^ 2 * c.D + (c.L + 1) * (2 * c.L + 2)) := by
        positivity
      unfold Consts.speed
      linarith
    unfold Consts.arc
    constructor <;> linarith
  have hN0 : nlerp T (Z 0) 0 = T := nlerp_zero h1 hfam.start
  have hN1 : nlerp T (Z 0) 1 = Z 0 := nlerp_one h1 hfam.start
  have hM0 : nlerp (Z 1) X' 0 = Z 1 := nlerp_zero h4 hfam.finish
  have hM1 : nlerp (Z 1) X' 1 = X' := nlerp_one h4 hfam.finish
  obtain ⟨q, hq, hqb⟩ := hfam.flat
  have fam := energy_family hc hL hfam hd hX q hq hqb
  set E := spinEnergy c.tests U with hE
  set M := max (E T) (E X') with hM
  have hTM : E T ≤ M := le_max_left _ _
  have hXM : E X' ≤ M := le_max_right _ _
  have hZ0 : E (Z 0) ≤ E T + c.eps := by
    have := e1 1 z1mem
    rwa [hN1] at this
  have hZ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : E (Z t) ≤ E T + 2 * c.eps := by
    have a := (abs_le.mp (fam t ht)).2
    have a0 := (abs_le.mp (fam 0 z0mem)).1
    linarith
  have h01 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : E (nlerp T (Z 0) t) ≤ M + 4 * c.eps := by
    have := e1 t ht
    linarith
  have h12 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : E (Z t) ≤ M + 4 * c.eps := by
    have := hZ t ht
    linarith
  have h23 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : E (nlerp (Z 1) X' t) ≤ M + 4 * c.eps := by
    have a := e3 t ht
    have a1 := mul_le_mul_of_nonneg_left (show E (Z 1) ≤ M + 2 * c.eps by
      linarith [hZ 1 z1mem]) (by linarith [ht.2] : 0 ≤ 1 - t)
    have a2 := mul_le_mul_of_nonneg_left (show E X' ≤ M + 2 * c.eps by linarith) ht.1
    linarith
  have arc1 := Tame.compactArc hc hL hd hX (γ := nlerp T (Z 0)) (height := M + 4 * c.eps)
    hN0 hN1 t1 h01 (fun t ht u hu x => (norm_nlerp_sub_le h1 hfam.start ht hu x).trans
      (mul_le_mul_of_nonneg_right (by linarith [hspeed.1]) (abs_nonneg _))) hspeed.2
  have arc2 := Tame.compactArc hc hL hd hX (γ := Z) (height := M + 4 * c.eps)
    rfl rfl hfam.tame h12 hfam.speed hspeed.2
  have arc3 := Tame.compactArc hc hL hd hX (γ := nlerp (Z 1) X') (height := M + 4 * c.eps)
    hM0 hM1 t3 h23 (fun t ht u hu x => (norm_nlerp_sub_le h4 hfam.finish ht hu x).trans
      (mul_le_mul_of_nonneg_right (by linarith [hspeed.1]) (abs_nonneg _))) hspeed.2
  have node (w : Config g.X 3) (hw : Tame c s g p X w) (hwE : E w ≤ M + 4 * c.eps) :
      agreesOff (Compact.ball (refineCorner g p) (radP c s)) T w ∧
        Del.marginAt c.tests (Compact.ball (refineCorner g p) (radP c s))
          (min (c.tests.τ / 8) (c.tests.ε / 4)) w ∧ E w ≤ M + 4 * c.eps := by
    refine ⟨fun x hx => ?_, hw.margin hc hL hd hX, hwE⟩
    rw [mem_ball_iff] at hx
    have hx' : ¬ Near (refineCorner g p) (radO c s) x := fun h =>
      hx (near_mono h (radO_le_radP hc hL))
    rw [hfam.tameT.off x hx', hw.off x hx']
  refine ⟨3, le_rfl, ![T, Z 0, Z 1, X'], fun _ => c.arc, rfl, rfl, fun _ => hspeed.2.le,
    by simp, fun j => ?_, fun j => Or.inl ?_⟩
  · fin_cases j
    · exact node T hfam.tameT (by linarith)
    · exact node (Z 0) (hfam.tame 0 z0mem) (h12 0 z0mem)
    · exact node (Z 1) (hfam.tame 1 z1mem) (h12 1 z1mem)
    · exact node X' hfam.tameX' (by linarith)
  · fin_cases j
    · exact arc1
    · exact arc2
    · exact arc3

end

end SigmaModel.DelChildInsertionPath

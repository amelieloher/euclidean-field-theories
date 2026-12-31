module

public import SigmaModel.Proofs.Grad.TaylorJetsZero.Objects
public import SigmaModel.Proofs.Grad.TaylorJetsZero.Normalize
import SigmaModel.Proofs.Tools.Jet.Composition
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# Jet bounds for the prediction, for `GradTaylorJetsZero`

P2:L3112–3121. Along a mixed direction the chords of the coarse spins and of the predicted
spins vanish to order one and `|PV| - 1` to order two, in any scale `s` bounding the chords
of the base field from the centre block.  Weights `om` grow away from the centre block.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.GradTaylorJetsZero

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.LiftFlatScore

/-- The jet of an affine function of the parameters. -/
theorem jet_affine {j : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (w : Fin j → F) :
    JetAt 3 (fun t : Fin j → ℝ => c + ∑ i, t i • w i) 0 (‖c‖ + ∑ i, ‖w i‖) := by
  let L : (Fin j → ℝ) →L[ℝ] F :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) i).smulRight (w i)
  have hL : ‖L‖ ≤ ∑ i, ‖w i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm t i) (norm_nonneg _)
  have h := (JetAt.const 3 c (0 : Fin j → ℝ)).add (JetAt.linear (r := 3) L 0)
  have he : (fun t : Fin j → ℝ => c + ∑ i, t i • w i) = fun t => c + L t := by
    funext t
    simp [L]
  rw [he]
  refine h.mono (add_le_add le_rfl ?_)
  rw [norm_zero, max_eq_left zero_le_one, mul_one]
  exact hL

/-- Uniform exponential mass of the coarse tori. -/
@[expose] def Mass (a M : ℝ) : Prop :=
  ∀ (R : ℕ) [NeZero R] (x : Site R R), ∑ y, Real.exp (-(a/2) * siteDist x y) ≤ M

theorem Mass.nonneg {a M : ℝ} (h : Mass a M) : 0 ≤ M :=
  (Finset.sum_nonneg fun _ _ => (Real.exp_nonneg _)).trans (h 1 0)

/-- The chords of the base field from the centre block are bounded by the scale. -/
@[expose] def Chords {d : ℕ} {a B κ : ℝ} (S : Setup d a B κ) (s : ℝ) : Prop :=
  ∀ Y, ‖(S.V Y : Amb (d+1)) - S.V S.X‖ ≤ S.om Y * s

namespace Setup

variable {d : ℕ} {a B κ : ℝ} (S : Setup d a B κ)

theorem one_le_om (hκ : 0 ≤ κ) (Y : S.g.Y) : 1 ≤ S.om Y :=
  Real.one_le_exp (mul_nonneg hκ (Nat.cast_nonneg _))

theorem om_pos (Y : S.g.Y) : 0 < S.om Y := Real.exp_pos _

theorem om_centre : S.om S.X = 1 := by
  rw [om, (Bg.PathGeometry.dist_zero_iff S.X S.X).mpr rfl, Nat.cast_zero, mul_zero,
    Real.exp_zero]

theorem norm_coarseDir (hκ : 0 ≤ κ) (Y : S.g.Y) (i : Fin S.j) : ‖S.coarseDir Y i‖ ≤ S.om Y := by
  unfold coarseDir
  split
  · rename_i h
    have hl := S.hlam i
    rw [h] at hl
    change 0 ≤ S.lam i ∧ S.lam i ≤ S.om Y at hl
    rw [norm_smul, Real.norm_of_nonneg hl.1]
    exact (mul_le_of_le_one_right hl.1 (S.hv i).2).trans hl.2
  · rw [norm_zero]
    exact zero_le_one.trans (S.one_le_om hκ Y)

theorem norm_fineDir (hκ : 0 ≤ κ) (y : S.g.X) (i : Fin S.j) :
    ‖S.fineDir y i‖ ≤ S.om (S.g.index y) := by
  unfold fineDir
  split
  · rename_i h
    have hl := S.hlam i
    rw [h] at hl
    change 0 ≤ S.lam i ∧ S.lam i ≤ S.om (S.g.index y) at hl
    rw [norm_smul, Real.norm_of_nonneg hl.1]
    exact (mul_le_of_le_one_right hl.1 (S.hv i).1).trans hl.2
  · rw [norm_zero]
    exact zero_le_one.trans (S.one_le_om hκ _)

theorem sum_norm_le {F : Type*} [SeminormedAddCommGroup F] (w : Fin S.j → F) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖w i‖ ≤ c) : ∑ i, ‖w i‖ ≤ 3 * c := by
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.hj) hc

theorem jet_coarse (hκ : 0 ≤ κ) (Y : S.g.Y) :
    JetAt 3 (fun t => (S.path t).1 Y) 0 (4 * S.om Y) := by
  refine (jet_affine (S.V Y : Amb (d+1)) (S.coarseDir Y)).mono ?_
  have h := S.sum_norm_le (S.coarseDir Y) (S.om_pos Y).le (S.norm_coarseDir hκ Y)
  rw [show ‖(S.V Y : Amb (d+1))‖ = 1 by simp]
  linarith [S.one_le_om hκ Y]

theorem jet_fine (hκ : 0 ≤ κ) (y : S.g.X) :
    JetAt 3 (fun t => (S.path t).2 y) 0 (3 * S.om (S.g.index y)) := by
  have h := jet_affine (0 : Amb d) (S.fineDir y)
  simp only [zero_add, norm_zero] at h
  exact h.mono (S.sum_norm_le (S.fineDir y) (S.om_pos _).le (S.norm_fineDir hκ y))

theorem coarse_zero (Y : S.g.Y) : (S.path 0).1 Y = (S.V Y : Amb (d+1)) := by
  rw [path_zero]
  rfl

theorem fine_zero (y : S.g.X) : (S.path 0).2 y = 0 := by
  rw [path_zero]
  rfl

theorem hat_coarse_zero (Y : S.g.Y) : hat ((S.path 0).1 Y) = (S.V Y : Amb (d+1)) := by
  rw [coarse_zero, hat, show ‖(S.V Y : Amb (d+1))‖ = 1 by simp, inv_one, one_smul]

theorem predv_zero (y : S.g.X) :
    predv S.D y (S.path 0) = S.g.predict S.D.φ S.D.incoming.K S.V y := by
  unfold predv Grid.predict
  simp only [hat_coarse_zero]

theorem pdir_zero (y : S.g.X) : pdir S.D y (S.path 0) = S.D.pred S.V y := by
  unfold pdir
  rw [predv_zero]
  rfl

theorem norm_pred (y : S.g.X) : ‖S.D.pred S.V y‖ = 1 := (S.hE y).1

/-- Near the base point all normalized coarse spins are unit vectors. -/
theorem eventually_unit : ∀ᶠ t in 𝓝 0, ∀ Y, ‖hat ((S.path t).1 Y)‖ = 1 := by
  rw [eventually_all]
  intro Y
  have hc : ContinuousAt (fun t => (S.path t).1 Y) 0 :=
    ((continuous_apply Y).comp (continuous_fst.comp S.path_continuous)).continuousAt
  have hne : (S.path 0).1 Y ≠ 0 := by
    rw [coarse_zero]
    exact norm_ne_zero_iff.mp (by simp)
  filter_upwards [hc.eventually_ne hne] with t ht
  exact norm_hat ht

/-- The prediction weights against a power of the block weight. -/
theorem sum_P {M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hM : Mass a M)
    (hκa : 12 * κ ≤ a) (y : S.g.X) (n : ℕ) (hn : n ≤ 6) :
    ∑ Y, ‖S.g.P S.D.φ S.D.incoming.K y Y‖ * S.om Y ^ n ≤
      B * M * S.om (S.g.index y) ^ n := by
  have _ := ha
  have hterm (Y : S.g.Y) : ‖S.g.P S.D.φ S.D.incoming.K y Y‖ * S.om Y ^ n ≤
      (B * S.om (S.g.index y) ^ n) * Real.exp (-(a/2) * siteDist (S.g.index y) Y) := by
    have htri : S.om Y ≤ S.om (S.g.index y) * Real.exp (κ * siteDist (S.g.index y) Y) := by
      unfold om
      rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Bg.PathGeometry.dist_triangle S.X (S.g.index y) Y) hκ
    have hpow : S.om Y ^ n ≤
        S.om (S.g.index y) ^ n * Real.exp ((n * κ) * siteDist (S.g.index y) Y) := by
      refine (pow_le_pow_left₀ (S.om_pos Y).le htri n).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
    have hexp : Real.exp (-a * siteDist (S.g.index y) Y) *
        Real.exp ((n * κ) * siteDist (S.g.index y) Y) ≤
          Real.exp (-(a/2) * siteDist (S.g.index y) Y) := by
      rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have : (n : ℝ) * κ ≤ 6 * κ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hκ
      linarith
    rw [Real.norm_eq_abs]
    refine (mul_le_mul (S.hP y Y) hpow (pow_nonneg (S.om_pos Y).le _)
      (mul_nonneg hB (Real.exp_nonneg _))).trans ?_
    calc _ = (B * S.om (S.g.index y) ^ n) * (Real.exp (-a * siteDist (S.g.index y) Y) *
          Real.exp ((n * κ) * siteDist (S.g.index y) Y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp
          (mul_nonneg hB (pow_nonneg (S.om_pos _).le _))
  refine (Finset.sum_le_sum fun Y _ => hterm Y).trans ?_
  rw [← Finset.mul_sum, mul_right_comm B M]
  exact mul_le_mul_of_nonneg_left (hM _ _) (mul_nonneg hB (pow_nonneg (S.om_pos _).le _))

theorem sum_P_one {M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hM : Mass a M)
    (hκa : 12 * κ ≤ a) (y : S.g.X) :
    ∑ Y, ‖S.g.P S.D.φ S.D.incoming.K y Y‖ ≤ B * M := by
  have h := S.sum_P ha hB hκ hM hκa y 0 (by norm_num)
  simpa only [pow_zero, mul_one] using h

end Setup

/-- The normalized coarse spins. -/
theorem coarse_spin (d : ℕ) (a B κ : ℝ) (hκ : 0 ≤ κ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (S : Setup d a B κ) (Y : S.g.Y),
      JetAt 3 (fun t => hat ((S.path t).1 Y)) 0 (c * S.om Y ^ 3) := by
  obtain ⟨C, hC, h⟩ := Tools.jetAt_normalize.{0} 3 (V := Amb (d+1))
    (isCompact_sphere (0 : Amb (d+1)) 1) fun y hy => by
      rintro rfl
      simp at hy
  refine ⟨64 * C, by linarith, fun S Y => ?_⟩
  have h' := h (S.jet_coarse hκ Y) (by
    rw [S.coarse_zero, mem_sphere_zero_iff_norm]
    simp)
  have h4 : (1 : ℝ) ≤ 4 * S.om Y := by linarith [S.one_le_om hκ Y]
  rw [max_eq_right h4] at h'
  exact h'.mono (le_of_eq (by ring))

/-- The chords of the normalized coarse spins from the centre block vanish to order one. -/
theorem coarse_chord (d : ℕ) (a B κ : ℝ) (hκ : 0 ≤ κ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (S : Setup d a B κ) (s : ℝ), 0 < s → s ≤ 1 → Chords S s → ∀ (Y : S.g.Y),
      Scaled s 1 (c * S.om Y ^ 3)
        (fun t => hat ((S.path t).1 Y) - hat ((S.path t).1 S.X)) ∧
      Scaled s 0 c (fun t => hat ((S.path t).1 S.X)) := by
  obtain ⟨c, hc, h⟩ := coarse_spin d a B κ hκ
  refine ⟨2 * c, by linarith, fun S s hs hs1 hch Y => ⟨?_, ?_⟩⟩
  · have hX := h S S.X
    rw [S.om_centre, one_pow, mul_one] at hX
    have hv : ‖hat ((S.path 0).1 Y) - hat ((S.path 0).1 S.X)‖ ≤ S.om Y * s := by
      rw [S.hat_coarse_zero, S.hat_coarse_zero]
      exact hch Y
    refine (Scaled.of_value ((h S Y).sub hX) hs hs1 hv).mono ?_
    have h1 := S.one_le_om hκ Y
    have h3 : 1 ≤ S.om Y ^ 3 := one_le_pow₀ h1
    refine max_le ?_ ?_
    · refine (le_self_pow₀ h1 (by norm_num : 3 ≠ 0)).trans
        (le_mul_of_one_le_left (pow_nonneg (S.om_pos Y).le _) (by linarith))
    · have := le_mul_of_one_le_right (zero_le_one.trans hc) h3
      linarith
  · have hX := h S S.X
    rw [S.om_centre, one_pow, mul_one] at hX
    exact (Scaled.of_jet hX hs.le hs1).mono (by linarith)

/-- The unnormalized prediction. -/
theorem pred_jets (d : ℕ) {a B κ M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hκa : 12 * κ ≤ a) (hM : Mass a M) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (S : Setup d a B κ) (s : ℝ), 0 < s → s ≤ 1 → Chords S s → ∀ (y : S.g.X),
      Scaled s 0 (c * S.om (S.g.index y) ^ 6) (fun t => predv S.D y (S.path t)) ∧
      Scaled s 1 (c * S.om (S.g.index y) ^ 6)
        (fun t => predv S.D y (S.path t) - hat ((S.path t).1 S.X)) ∧
      Scaled s 2 (c * S.om (S.g.index y) ^ 6)
        (fun t => ‖predv S.D y (S.path t)‖ ^ 2 - 1) := by
  obtain ⟨c, hc, h⟩ := coarse_chord d a B κ hκ
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hBM : 0 ≤ B * M := mul_nonneg hB hM.nonneg
  set K : ℝ := c * (B * M) + c + 8 * c ^ 2 * (B * M) + 8 * (c * (B * M)) ^ 2 + 1 with hK
  have k1 : 0 ≤ c * (B * M) := mul_nonneg hc0 hBM
  have k2 : 0 ≤ 8 * c ^ 2 * (B * M) := mul_nonneg (by positivity) hBM
  have k3 : 0 ≤ 8 * (c * (B * M)) ^ 2 := by positivity
  refine ⟨K, by linarith, fun S s hs hs1 hch y => ?_⟩
  set w := S.om (S.g.index y) with hw
  have hw1 : 1 ≤ w := S.one_le_om hκ _
  have hw0 : 0 ≤ w := zero_le_one.trans hw1
  have h36 : w ^ 3 ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
  have h6 : 1 ≤ w ^ 6 := one_le_pow₀ hw1
  let P := fun Y => S.g.P S.D.φ S.D.incoming.K y Y
  let e := fun t => hat ((S.path t).1 S.X)
  let u := fun (Y : S.g.Y) t => hat ((S.path t).1 Y) - e t
  have hu (Y : S.g.Y) : Scaled s 1 (c * S.om Y ^ 3) (u Y) := (h S s hs hs1 hch Y).1
  have he : Scaled s 0 c e := (h S s hs hs1 hch S.X).2
  have hdecomp (t : Fin S.j → ℝ) : predv S.D y (S.path t) - e t = ∑ Y, P Y • u Y t := by
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show ∑ Y, P Y = 1 from S.hP1 y, one_smul]
    rfl
  have hδ : Scaled s 1 (c * (B * M) * w ^ 3) (fun t => predv S.D y (S.path t) - e t) := by
    have hsum := Scaled.sum (s := s) (n := 1) (f := fun Y t => P Y • u Y t)
      (B := fun Y => ‖P Y‖ * (c * S.om Y ^ 3)) Finset.univ fun Y _ => (hu Y).const_smul (P Y)
    refine (hsum.congr (Eventually.of_forall hdecomp)).mono ?_
    have hP := S.sum_P ha hB hκ hM hκa y 3 (by norm_num)
    calc ∑ Y, ‖P Y‖ * (c * S.om Y ^ 3) = c * ∑ Y, ‖P Y‖ * S.om Y ^ 3 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ c * (B * M * w ^ 3) := mul_le_mul_of_nonneg_left hP hc0
      _ = _ := by ring
  have hb : Scaled s 0 (K * w ^ 6) (fun t => predv S.D y (S.path t)) := by
    have hadd := (hδ.lower (m := 0) (by norm_num) hs hs1).add he
    refine (hadd.congr (Eventually.of_forall fun t => by
      change _ = (predv S.D y (S.path t) - e t) + e t
      rw [sub_add_cancel])).mono ?_
    calc c * (B * M) * w ^ 3 + c ≤ c * (B * M) * w ^ 6 + c * w ^ 6 :=
          add_le_add (mul_le_mul_of_nonneg_left h36 k1) (le_mul_of_one_le_right hc0 h6)
      _ = (c * (B * M) + c) * w ^ 6 := by ring
      _ ≤ K * w ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 _)
  refine ⟨hb, hδ.mono ?_, ?_⟩
  · exact mul_le_mul (by linarith) h36 (pow_nonneg hw0 _) (by linarith)
  have hsq : Scaled s 2 (∑ Y, ‖P Y‖ * (8 * c ^ 2 * S.om Y ^ 6))
      (fun t => ∑ Y, P Y • inner ℝ (u Y t) (u Y t)) := by
    refine Scaled.sum Finset.univ fun Y _ => ?_
    refine (((hu Y).inner (hu Y)).mono (le_of_eq ?_)).const_smul (P Y)
    ring
  have hr := (hsq.const_smul (-1)).add (hδ.inner hδ)
  have hid : ∀ᶠ t in 𝓝 0, ‖predv S.D y (S.path t)‖ ^ 2 - 1 =
      (-1 : ℝ) • (∑ Y, P Y • inner ℝ (u Y t) (u Y t)) +
        inner ℝ (predv S.D y (S.path t) - e t) (predv S.D y (S.path t) - e t) := by
    filter_upwards [S.eventually_unit] with t ht
    have hm := sq_norm_unit_mean (e t) (ht S.X) (fun Y => hat ((S.path t).1 Y)) ht P (S.hP1 y)
    change ‖∑ Y, P Y • hat ((S.path t).1 Y)‖ ^ 2 - 1 = _
    rw [hm, hdecomp]
    simp only [real_inner_self_eq_norm_sq, smul_eq_mul, neg_one_mul]
    rfl
  refine (hr.congr hid).mono ?_
  have hP := S.sum_P ha hB hκ hM hκa y 6 le_rfl
  have h1 : ∑ Y, ‖P Y‖ * (8 * c ^ 2 * S.om Y ^ 6) ≤ 8 * c ^ 2 * (B * M) * w ^ 6 := by
    calc _ = 8 * c ^ 2 * ∑ Y, ‖P Y‖ * S.om Y ^ 6 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 8 * c ^ 2 * (B * M * w ^ 6) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = _ := by ring
  have h2 : 8 * (c * (B * M) * w ^ 3) * (c * (B * M) * w ^ 3) =
      8 * (c * (B * M)) ^ 2 * w ^ 6 := by ring
  rw [norm_neg, norm_one, one_mul, h2]
  calc _ ≤ 8 * c ^ 2 * (B * M) * w ^ 6 + 8 * (c * (B * M)) ^ 2 * w ^ 6 := add_le_add h1 le_rfl
    _ = (8 * c ^ 2 * (B * M) + 8 * (c * (B * M)) ^ 2) * w ^ 6 := by ring
    _ ≤ K * w ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw0 _)

end SigmaModel.GradTaylorJetsZero

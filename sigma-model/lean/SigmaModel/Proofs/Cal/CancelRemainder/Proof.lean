module

public import SigmaModel.Statements.Cal.Smoothing
public import SigmaModel.Proofs.Cal.CancelRemainder.Path
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# `CalCancelRemainder.proof`, P2:L4934–4938

A remainder which vanishes at alignment is at most `12 m ε a` on the good set of the patch.
The configuration is replaced outside the patch by the centre spin and joined to the aligned
one by the radially normalized segment. The segment stays in the good set, and its velocity
is tangent and at most `4 ε` times the graph distance to the centre.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel

open Compact Stiff Cal

/-- Target `CalCancelRemainder`, P2:L4934–4938. -/
theorem CalCancelRemainder.proof : CalCancelRemainder.Stmt := by
  intro s hs l S i x m ε a hε ha hsmall _ halign hloc hreg hder V hV
  have := s.levelNeZero hs true i
  obtain ⟨U, hU, hUV, hcd⟩ := hreg
  set R := normalizedExtension (S.remainder i x) with hR
  -- the configuration seen by the patch, and its displacement from the centre spin
  set W : Level s true i := fun z => if z ∈ ball x m then V z else V x with hW
  set e : Amb s.n := (V x : Amb s.n) with he
  set d : s.LevelSite true i → Amb s.n := fun z => (W z : Amb s.n) - e with hd
  have hin : ∀ z, z ∈ ball x m → d z = (V z : Amb s.n) - e := fun z hz => by
    simp only [hd, hW, ite_eq_left hz]
  have hout : ∀ z, z ∉ ball x m → d z = 0 := fun z hz => by
    simp only [hd, hW, ite_eq_right hz, he, sub_self]
  have hWa : ∀ z, e + d z = (W z : Amb s.n) := fun z => add_sub_cancel _ _
  -- size of the displacement
  have hdist : ∀ z, z ∈ ball x m → ‖d z‖ ≤ 3 * ε * siteDist z x ∧ siteDist z x ≤ 2 * m := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [hin z hz]
      exact CalCancelRemainder.norm_sub_centre_le (by positivity) hV hz
    · have h := (JoinCutoff.mem_ball_iff x z m).1 hz
      rw [joinRadius, max_le_iff] at h
      unfold siteDist
      omega
  have h6 : ∀ z, ‖d z‖ ≤ 6 * m * ε := by
    intro z
    by_cases hz : z ∈ ball x m
    · have h : (siteDist z x : ℝ) ≤ 2 * m := by exact_mod_cast (hdist z hz).2
      nlinarith [(hdist z hz).1, mul_le_mul_of_nonneg_left h hε.le]
    · rw [hout z hz, norm_zero]
      positivity
  have hd16 : ∀ z, ‖d z‖ ≤ 1 / 16 := fun z => (h6 z).trans (by linarith)
  have hunit : ∀ q : Sph s.n, ‖(q : Amb s.n)‖ = 1 := fun q => by simp
  have he1 : ‖e‖ = 1 := hunit _
  -- the segment from the aligned configuration stays away from the origin
  have hlow : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ ‖e + t • d z‖ ∧ 15 / 16 ≤ ‖e + t • d z‖ := by
    intro z t ht
    constructor
    · have hW1 : ‖(W z : Amb s.n)‖ = 1 := hunit _
      have hed : 0 ≤ ⟪e, (W z : Amb s.n)⟫ := by
        have h := norm_sub_sq_real (W z : Amb s.n) e
        rw [hW1, he1, real_inner_comm] at h
        change ‖d z‖ ^ 2 = _ at h
        nlinarith [hd16 z, norm_nonneg (d z)]
      have hseg : e + t • d z = (1 - t) • e + t • (W z : Amb s.n) := by
        rw [← hWa z]
        module
      have h : ⟪e + t • d z, (W z : Amb s.n)⟫ ≤ ‖e + t • d z‖ := by
        simpa only [hW1, mul_one] using real_inner_le_norm (e + t • d z) (W z : Amb s.n)
      rw [hseg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hW1, ← hseg] at h
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hed]
    · have h := norm_sub_norm_le e (-(t • d z))
      rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_of_nonneg ht.1, he1] at h
      nlinarith [mul_le_mul ht.2 (hd16 z) (norm_nonneg _) zero_le_one]
  have hne : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) 1, e + t • d z ≠ 0 := fun z t ht =>
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hlow z t ht).2)
  set P : ℝ → s.LevelSite true i → Amb s.n :=
    fun t z => ‖e + t • d z‖⁻¹ • (e + t • d z) with hP
  -- the normalized segment consists of good configurations
  have hgood : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ q : Level s true i,
      Bg.ambientConfig q = P t ∧ cancelGood i x m ε q := by
    intro t ht
    have hsph : ∀ z, P t z ∈ Metric.sphere (0 : Amb s.n) 1 := fun z => by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm (𝕜 := ℝ) (hne z t ht)
    refine ⟨fun z => ⟨P t z, hsph z⟩, rfl, fun b h1 h2 => ?_⟩
    change ‖P t b.1 - P t b.tip‖ ≤ 3 * ε
    rcases ht.1.eq_or_lt with h0 | h0
    · simp only [hP, ← h0, zero_smul, add_zero, sub_self, norm_zero]
      positivity
    refine le_of_mul_le_mul_left ?_ h0
    refine (CalCancelRemainder.mul_norm_normalize_sub_le _ _ ht.1 (hlow b.1 t ht).1
      (hlow b.tip t ht).1).trans ?_
    have hdiff : d b.1 - d b.tip = (V b.1 : Amb s.n) - (V b.tip : Amb s.n) := by
      rw [hin _ h1, hin _ h2, sub_sub_sub_cancel_right]
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1, hdiff]
    exact mul_le_mul_of_nonneg_left (hV b h1 h2) ht.1
  -- the derivative of the remainder along the segment
  have hstep : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ D : Tensor s.n l,
      HasDerivAt (fun u => R (P u)) D t ∧ ‖D‖ ≤ 8 * m * ε * a := by
    intro t ht
    obtain ⟨q, hq, hqg⟩ := hgood t ht
    choose w hw htan hwn using fun z =>
      CalCancelRemainder.exists_hasDerivAt_normalize e (d z) t (hne z t ht)
    have hPd : HasDerivAt P w t := hasDerivAt_pi.2 hw
    have hRd : DifferentiableAt ℝ R (P t) :=
      (hcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hq ▸ hUV q hqg))
    refine ⟨fderiv ℝ R (P t) w, hRd.hasFDerivAt.comp_hasDerivAt t hPd, ?_⟩
    have hwb : ∀ z, ‖w z‖ ≤ 8 * m * ε := by
      intro z
      refine (hwn z).trans ?_
      by_cases hz : z ∈ ball x m
      · have hinv : ‖e + t • d z‖⁻¹ ≤ 4 / 3 :=
          inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) (hlow z t ht).2)
        have h : (siteDist z x : ℝ) ≤ 2 * m := by exact_mod_cast (hdist z hz).2
        have := mul_le_mul hinv (hdist z hz).1 (norm_nonneg _) (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_left h hε.le]
      · rw [hout z hz, norm_zero, mul_zero]
        positivity
    rcases (show (0 : ℝ) ≤ 8 * m * ε by positivity).eq_or_lt with hk | hk
    · have hw0 : w = 0 := funext fun z => norm_le_zero_iff.1 (hk ▸ hwb z)
      rw [hw0, map_zero, norm_zero]
      positivity
    have h := hder q hqg ((8 * m * ε)⁻¹ • w) fun z => by
      constructor
      · change ⟪Bg.ambientConfig q z, (8 * m * ε)⁻¹ • w z⟫ = 0
        rw [hq, real_inner_smul_right, htan z, mul_zero]
      · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le)]
        refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
        exact inv_mul_le_one_of_le₀ (hwb z) hk.le
    rw [hq, ← hR, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hk.le)] at h
    exact (inv_mul_le_iff₀ hk).1 h
  choose! D hD hDn using hstep
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun u => R (P u)) (f' := D) (C := 8 * m * ε * a)
    (fun t ht => (hD t ht).hasDerivWithinAt)
    (fun t ht => hDn t (Set.Ico_subset_Icc_self ht))
  -- the two ends of the segment
  have h0 : R (P 0) = 0 := by
    have hP0 : P 0 = fun _ => e := by
      funext z
      simp only [hP, zero_smul, add_zero, he1, inv_one, one_smul]
    rw [hP0]
    exact (CompactMinimumComparison.normalizedExtension_coe (S.remainder i x)
      (fun _ => V x)).trans (halign (V x))
  have h1 : R (P 1) = S.remainder i x V := by
    have hP1 : P 1 = fun z => (W z : Amb s.n) := by
      funext z
      simp only [hP, one_smul, hWa, hunit, inv_one]
    rw [hP1]
    refine (CompactMinimumComparison.normalizedExtension_coe (S.remainder i x) W).trans ?_
    exact hloc W V fun z hz => ite_eq_left hz
  rw [h0, h1, sub_zero] at hmvt
  refine hmvt.trans (mul_le_mul_of_nonneg_right ?_ ha)
  exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) hε.le

end SigmaModel

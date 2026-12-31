module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# Rescaled one-site derivatives of the zonal kernel (L3280–L3282)
-/

public section

open Set Metric Filter
open scoped Topology

namespace SigmaModel.Bg.ZonalWeighted

noncomputable section

variable {n r : ℕ}

abbrev SpinEnd (n : ℕ) := Amb n →L[ℝ] Amb n
private abbrev Order : WithTop ENat := (⊤ : ENat)

private def scaledProfile (ε : ℝ) (z : Amb n) : ℝ :=
  Real.smoothTransition (3 - ‖z‖ ^ 2) * (1 - ε ^ 2 * ‖z‖ ^ 2 / 2) *
    expNegInvGlue (1 - ‖z‖ ^ 2 * (1 - ε ^ 2 * ‖z‖ ^ 2 / 4))

private theorem smooth_scaledProfile : ContDiff ℝ Order
    (fun p : ℝ × Amb n => scaledProfile p.1 p.2) := by
  have hn : ContDiff ℝ Order (fun p : ℝ × Amb n => ‖p.2‖ ^ 2) :=
    (show ContDiff ℝ Order (fun x : Amb n => ‖x‖ ^ 2) from contDiff_norm_sq ℝ).comp contDiff_snd
  have hε : ContDiff ℝ Order (fun p : ℝ × Amb n => p.1 ^ 2) := contDiff_fst.pow 2
  have hsc := hε.mul hn
  exact (((Real.smoothTransition.contDiff).comp (contDiff_const.sub hn)).mul
    (contDiff_const.sub (hsc.div_const 2))).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub
        (hn.mul (contDiff_const.sub (hsc.div_const 4)))))

private theorem scaledProfile_eq {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (e v : Sph n) :
    scaledProfile ε (ε⁻¹ • ((e : Amb n) - (v : Amb n))) = zonalProfile ε e v := by
  let z := ε⁻¹ • ((e : Amb n) - (v : Amb n))
  have hs : ε ^ 2 * ‖z‖ ^ 2 = dist e v ^ 2 := by
    change ε ^ 2 * ‖ε⁻¹ • ((e : Amb n) - (v : Amb n))‖ ^ 2 =
      ‖(e : Amb n) - (v : Amb n)‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, ← mul_assoc,
      ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, one_mul]
  have hh : height e v = 1 - ε ^ 2 * ‖z‖ ^ 2 / 2 := by
    rw [hs, dist_sq_sph]
    ring
  have hb : ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 / ε ^ 2 =
      ‖z‖ ^ 2 * (1 - ε ^ 2 * ‖z‖ ^ 2 / 4) := by
    rw [norm_sq_proj, norm_eq_of_mem_sphere, one_pow, hh]
    field_simp [hε.ne']
    ring
  change scaledProfile ε z = Real.smoothTransition (4 * height e v - 2) *
    height e v * expNegInvGlue (1 - ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 / ε ^ 2)
  rw [scaledProfile, ← hh, ← hb]
  by_cases hz : ‖z‖ ^ 2 ≤ 2
  · have he : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hε' _
    have hv : 3 / 4 ≤ height e v := by
      rw [hh]
      nlinarith [mul_le_mul he hz (sq_nonneg _) (by norm_num : 0 ≤ (1 / 2 : ℝ) ^ 2)]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
  · have hlarge : 2 < ‖z‖ ^ 2 := lt_of_not_ge hz
    have h₁ : 1 / 2 < height e v →
        expNegInvGlue (1 - ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 / ε ^ 2) = 0 := by
      intro hv
      rw [hb, expNegInvGlue.zero_of_nonpos]
      have he : 1 - ε ^ 2 * ‖z‖ ^ 2 / 4 = (1 + height e v) / 2 := by rw [hh]; ring
      rw [he]
      nlinarith [mul_pos (sub_pos.mpr hlarge) (show 0 < 1 + height e v by linarith)]
    by_cases hv : 1 / 2 < height e v
    · rw [h₁ hv, mul_zero, mul_zero]
    · have he : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hε' _
      have hz' : 3 ≤ ‖z‖ ^ 2 := by
        by_contra! hcontra
        have he' := mul_le_mul he hcontra.le (sq_nonneg _) (by norm_num : 0 ≤ (1 / 2 : ℝ) ^ 2)
        rw [hh] at hv
        nlinarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith [le_of_not_gt hv])]

private abbrev Args (n r : ℕ) := (ℝ × Amb n) × Amb n × (Fin r → SpinEnd n)

private def tailArgs (p : Args n (r + 1)) : Args n r :=
  (p.1, p.2.1, Fin.tail p.2.2)

private def direction (p : Args n (r + 1)) : Args n r :=
  ((0, p.2.2 0 (p.2.1 + p.1.1 • p.1.2)), 0, 0)

private def scaledJet : (r : ℕ) → Args n r → ℝ
  | 0, p => scaledProfile p.1.1 p.1.2
  | r + 1, p => fderiv ℝ (scaledJet r) (tailArgs p) (direction p)

private theorem smooth_tailArgs : ContDiff ℝ Order (tailArgs : Args n (r + 1) → Args n r) := by
  have htail : ContDiff ℝ Order (fun p : Args n (r + 1) => Fin.tail p.2.2) := by
    apply contDiff_pi.mpr
    intro j
    exact ((ContinuousLinearMap.proj j.succ : (Fin (r + 1) → SpinEnd n) →L[ℝ] SpinEnd n)
      |>.contDiff.comp (contDiff_snd.comp contDiff_snd))
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk htail)

private theorem smooth_direction :
    ContDiff ℝ Order (direction : Args n (r + 1) → Args n r) := by
  have hA : ContDiff ℝ Order (fun p : Args n (r + 1) => p.2.2 0) :=
    (ContinuousLinearMap.proj 0 : (Fin (r + 1) → SpinEnd n) →L[ℝ] SpinEnd n)
      |>.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hq : ContDiff ℝ Order (fun p : Args n (r + 1) => p.2.1 + p.1.1 • p.1.2) :=
    (contDiff_fst.comp contDiff_snd).add
      ((contDiff_fst.comp contDiff_fst).smul (contDiff_snd.comp contDiff_fst))
  exact (contDiff_const.prodMk (hA.clm_apply hq)).prodMk contDiff_const

private theorem smooth_scaledJet (r : ℕ) : ContDiff ℝ Order (scaledJet (n := n) r) := by
  induction r with
  | zero => exact smooth_scaledProfile.comp contDiff_fst
  | succ r ih =>
    exact ((ih.fderiv_right (by simp)).comp smooth_tailArgs).clm_apply smooth_direction

private theorem scaledJet_off (r : ℕ) (p : Args n r) (hp : 2 < ‖p.1.2‖) :
    scaledJet r p = 0 := by
  induction r with
  | zero =>
    have h : 3 - ‖p.1.2‖ ^ 2 ≤ 0 := by nlinarith
    simp [scaledJet, scaledProfile, Real.smoothTransition.zero_of_nonpos h]
  | succ r ih =>
    have h : scaledJet r =ᶠ[𝓝 (tailArgs p)] fun _ => 0 := by
      have hc : Continuous (fun q : Args n r => ‖q.1.2‖) :=
        (continuous_snd.comp continuous_fst).norm
      filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds hp)] with q hq
      exact ih q hq
    rw [scaledJet, h.fderiv_eq]
    simp

private theorem scaledJet_uniform (n r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ p : Args n r, p.1.1 ∈ Icc 0 (1 / 2) → ‖p.2.1‖ ≤ 1 →
      (∀ j, ‖p.2.2 j‖ ≤ 1) → |scaledJet r p| ≤ B := by
  let S : Set (Args n r) := (Icc 0 (1 / 2) ×ˢ closedBall 0 2) ×ˢ
    (closedBall 0 1 ×ˢ closedBall 0 1)
  have hs : IsCompact S :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (smooth_scaledJet r).continuous.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hε hv hA
  by_cases hz : ‖p.1.2‖ ≤ 2
  · have hm : p ∈ S := ⟨⟨hε, by simpa [mem_closedBall] using hz⟩,
      ⟨by simpa [mem_closedBall] using hv, by
        rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        exact hA⟩⟩
    exact (by simpa only [Real.norm_eq_abs] using hB p hm : |scaledJet r p| ≤ B).trans
      (le_max_left _ _)
  · rw [scaledJet_off r p (lt_of_not_ge hz), abs_zero]
    exact zero_le_one.trans (le_max_right _ _)

def siteKernel (ε N : ℝ) (w : List (SpinEnd n)) (p : Amb n × Amb n) : ℝ :=
  ε⁻¹ ^ w.length * scaledJet w.length ((ε, ε⁻¹ • (p.1 - p.2)), p.2, w.get) / N

theorem smooth_siteKernel (ε N : ℝ) (w : List (SpinEnd n)) :
    ContDiff ℝ (⊤ : ENat) (siteKernel ε N w) := by
  apply ((contDiff_const.mul ((smooth_scaledJet w.length).comp _)).div_const _)
  exact (contDiff_const.prodMk ((contDiff_fst.sub contDiff_snd).const_smul ε⁻¹)).prodMk
    (contDiff_snd.prodMk contDiff_const)

theorem siteKernel_nil {ε N : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (e v : Sph n) :
    siteKernel ε N [] ((e : Amb n), (v : Amb n)) = zonalProfile ε e v / N := by
  simp only [siteKernel, List.length_nil, pow_zero, one_mul, scaledJet]
  rw [scaledProfile_eq hε hε']

theorem siteKernel_cons {ε : ℝ} (hε : 0 < ε) (N : ℝ) (w : List (SpinEnd n)) (A : SpinEnd n)
    (u v : Amb n) :
    fderiv ℝ (fun p => siteKernel ε N w (p, v)) u (A u) =
      siteKernel ε N (A :: w) (u, v) := by
  let p := fun q : Amb n => ((ε, ε⁻¹ • (q - v)), v, w.get)
  let D : Amb n →L[ℝ] Args n w.length :=
    (0 : Amb n →L[ℝ] ℝ).prod (ε⁻¹ • ContinuousLinearMap.id ℝ _) |>.prod 0
  have hp : HasFDerivAt p D u :=
    ((hasFDerivAt_const ε u).prodMk (((hasFDerivAt_id u).sub_const v).const_smul ε⁻¹)).prodMk
      (hasFDerivAt_const (v, w.get) u)
  have hd := ((smooth_scaledJet (n := n) w.length).differentiable (by simp) (p u)).hasFDerivAt
  have heq : (fun q => siteKernel ε N w (q, v)) =
      fun q => (ε⁻¹ ^ w.length / N) * scaledJet w.length (p q) := by
    funext q
    unfold siteKernel
    change ε⁻¹ ^ w.length * scaledJet w.length (p q) / N = _
    ring
  have hfd : fderiv ℝ (fun q => (ε⁻¹ ^ w.length / N) * scaledJet w.length (p q)) u =
      (ε⁻¹ ^ w.length / N) • (fderiv ℝ (scaledJet w.length) (p u)).comp D :=
    ((hd.comp u hp).const_mul (ε⁻¹ ^ w.length / N)).fderiv
  rw [heq, hfd]
  let p' : Args n (w.length + 1) := ((ε, ε⁻¹ • (u - v)), v, (A :: w).get)
  have ht : tailArgs p' = p u := rfl
  have hdir : direction p' = ((0, A u), 0, 0) := by
    have hq : v + ε • (ε⁻¹ • (u - v)) = u := by
      rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]; abel
    change ((0, A (v + ε • (ε⁻¹ • (u - v)))), 0, 0) = _
    rw [hq]
  have hD : D (A u) = ε⁻¹ • direction p' := by
    simp [D, hdir, Prod.smul_mk]
    change (0, (0 : Fin w.length → SpinEnd n)) = _
    congr 1
    funext i
    simp only [Pi.zero_apply, Pi.smul_apply]
    apply ContinuousLinearMap.ext
    intro z
    simp only [zero_apply, smul_apply, smul_zero]
  change (ε⁻¹ ^ w.length / N) * (fderiv ℝ (scaledJet w.length) (p u)) (D (A u)) =
    ε⁻¹ ^ (w.length + 1) * (fderiv ℝ (scaledJet w.length) (tailArgs p')) (direction p') / N
  rw [hD, ht, map_smul, smul_eq_mul, pow_succ]
  ring

theorem siteKernel_bound (n r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : List (SpinEnd n)), w.length = r → (∀ a ∈ w, ‖a‖ ≤ 1) →
      ∀ {ε N : ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < N → ∀ e v : Sph n,
      |siteKernel ε N w (e, v)| ≤ (closedBall e (2 * ε)).indicator
        (fun _ => B / ε ^ r / N) v := by
  obtain ⟨B, hB, hb⟩ := scaledJet_uniform n r
  refine ⟨B, hB, fun w hw hA ε N hε hε' hN e v => ?_⟩
  let p : Args n w.length := ((ε, ε⁻¹ • ((e : Amb n) - (v : Amb n))), v, w.get)
  change |ε⁻¹ ^ w.length * scaledJet w.length p / N| ≤ _
  by_cases hv : v ∈ closedBall e (2 * ε)
  · rw [indicator_of_mem hv, abs_div, abs_mul, abs_of_nonneg (pow_nonneg
      (inv_nonneg.mpr hε.le) _), abs_of_pos hN, ← hw, div_eq_inv_mul B, inv_pow]
    gcongr
    subst r
    exact hb p ⟨hε.le, hε'⟩ (by simp [p]) fun j => hA _ (List.get_mem w j)
  · rw [indicator_of_notMem hv, scaledJet_off w.length p, mul_zero, zero_div, abs_zero]
    change 2 < ‖ε⁻¹ • ((e : Amb n) - (v : Amb n))‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← div_eq_inv_mul, lt_div_iff₀ hε]
    rw [← dist_eq_norm]
    change 2 * ε < dist e v
    simpa [mem_closedBall, dist_comm v e] using hv

theorem siteKernel_zero_of_dist_gt (w : List (SpinEnd n)) (hw : ∀ a ∈ w, ‖a‖ ≤ 1)
    {ε N : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hN : 0 < N)
    (e v : Sph n) (hd : 2 * ε < dist e v) :
    siteKernel ε N w ((e : Amb n), (v : Amb n)) = 0 := by
  obtain ⟨B, _, hB⟩ := siteKernel_bound n w.length
  have h := hB w rfl hw hε hε' hN e v
  have hc : v ∉ closedBall e (2 * ε) := by
    simpa [mem_closedBall, dist_comm v e] using hd
  rw [indicator_of_notMem hc, abs_nonpos_iff] at h
  exact h

end

end SigmaModel.Bg.ZonalWeighted

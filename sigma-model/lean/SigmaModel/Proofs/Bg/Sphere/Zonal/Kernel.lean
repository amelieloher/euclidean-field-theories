module

public import SigmaModel.Proofs.Bg.Sphere.Zonal.Density

/-! # A rescaled smooth one-site kernel for L3280. -/

public section

open MeasureTheory Metric Set
open scoped BigOperators

namespace SigmaModel.Bg.Zonal

noncomputable section

abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

abbrev SpinMap (n : ℕ) := Amb n →L[ℝ] Amb n

/-- Coordinates centered at the integration variable and divided by the smoothing radius. -/
private def scaledProfile {n : ℕ} (p : Amb n × ℝ) : ℝ :=
  let d := ‖p.1‖ ^ 2
  let h := 1 - p.2 ^ 2 * d / 2
  Real.smoothTransition (4 - d) * Real.smoothTransition (4 * h - 2) * h *
    expNegInvGlue (1 - d * (1 - p.2 ^ 2 * d / 4))

private theorem smooth_scaledProfile {n : ℕ} :
    ContDiff ℝ smoothOrder (scaledProfile (n := n)) := by
  have hd : ContDiff ℝ smoothOrder (fun p : Amb n × ℝ => ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := Amb n)).comp contDiff_fst
  have he : ContDiff ℝ smoothOrder (fun p : Amb n × ℝ => p.2 ^ 2) := contDiff_snd.pow 2
  have hh : ContDiff ℝ smoothOrder (fun p : Amb n × ℝ => 1 - p.2 ^ 2 * ‖p.1‖ ^ 2 / 2) :=
    contDiff_const.sub ((he.mul hd).div_const 2)
  unfold scaledProfile
  exact (((Real.smoothTransition.contDiff.comp (contDiff_const.sub hd)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hh).sub contDiff_const))).mul hh).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub
      (hd.mul (contDiff_const.sub ((he.mul hd).div_const 4)))))

private theorem scaledProfile_eq {n : ℕ} {ε : ℝ} (hε : 0 < ε) (e v : Sph n) :
    scaledProfile (ε⁻¹ • ((e : Amb n) - (v : Amb n)), ε) = zonalProfile ε e v := by
  have hd : ‖ε⁻¹ • ((e : Amb n) - (v : Amb n))‖ ^ 2 = dist e v ^ 2 / ε ^ 2 := by
    change ‖ε⁻¹ • ((e : Amb n) - (v : Amb n))‖ ^ 2 =
      dist (e : Amb n) (v : Amb n) ^ 2 / ε ^ 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow, dist_eq_norm]
    ring
  let h := inner ℝ (e : Amb n) (v : Amb n)
  have hc : dist e v ^ 2 = 2 - 2 * h := chord_sq e v
  have hh : 1 - ε ^ 2 * (dist e v ^ 2 / ε ^ 2) / 2 = h := by
    rw [hc]
    field_simp; ring
  have hp : dist e v ^ 2 / ε ^ 2 * (1 - ε ^ 2 * (dist e v ^ 2 / ε ^ 2) / 4) =
      ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 / ε ^ 2 := by
    rw [hc, norm_spinProj_sq, show ‖(v : Amb n)‖ = 1 by simp]
    change (2 - 2 * h) / ε ^ 2 * (1 - ε ^ 2 * ((2 - 2 * h) / ε ^ 2) / 4) =
      (1 ^ 2 - h ^ 2) / ε ^ 2
    field_simp; ring
  by_cases hb : dist e v ^ 2 < 2 * ε ^ 2
  · have hb' : 1 ≤ 4 - dist e v ^ 2 / ε ^ 2 := by
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mpr hb
      linarith
    unfold scaledProfile zonalProfile
    dsimp only
    rw [hd, hp, hh, Real.smoothTransition.one_of_one_le hb', one_mul]
  · have hb' := le_of_not_gt hb
    have hz := profile_eq_zero_of_chord_sq hε hb'
    rw [hz]
    unfold scaledProfile
    dsimp only
    rw [hd, hp, hh]
    change Real.smoothTransition _ * (Real.smoothTransition (4 * h - 2)) * h * _ = 0
    by_cases h₀ : h ≤ 1 / 2
    · rw [Real.smoothTransition.zero_of_nonpos (x := 4 * h - 2) (by linarith),
        mul_zero, zero_mul, zero_mul]
    · rw [expNegInvGlue.zero_of_nonpos, mul_zero]
      rw [hc] at hb'
      have hh' : 0 ≤ h := by linarith [lt_of_not_ge h₀]
      have hh₁ : 0 ≤ 1 - h := by nlinarith
      rw [norm_spinProj_sq, show ‖(v : Amb n)‖ = 1 by simp, one_pow]
      exact sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hε)).mpr
        (by nlinarith [mul_nonneg hh' hh₁]))

private abbrev JetArgs (n r : ℕ) := Amb n × ℝ × Amb n × (Fin r → SpinMap n)

private def jetTail {n r : ℕ} (p : JetArgs n (r + 1)) : JetArgs n r :=
  (p.1, p.2.1, p.2.2.1, Fin.tail p.2.2.2)

private def jetDirection {n r : ℕ} (p : JetArgs n (r + 1)) : JetArgs n r :=
  (p.2.2.2 0 (p.2.2.1 + p.2.1 • p.1), 0)

private def scaledJet {n : ℕ} : (r : ℕ) → JetArgs n r → ℝ
  | 0, p => scaledProfile (p.1, p.2.1)
  | r + 1, p => fderiv ℝ (scaledJet r) (jetTail p) (jetDirection p)

private theorem smooth_jetTail {n r : ℕ} :
    ContDiff ℝ smoothOrder (jetTail (n := n) (r := r)) := by
  unfold jetTail
  have h : ContDiff ℝ smoothOrder (fun p : JetArgs n (r + 1) => Fin.tail p.2.2.2) :=
    contDiff_pi.mpr fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => SpinMap n)
        i.succ).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk h))

private theorem smooth_jetDirection {n r : ℕ} :
    ContDiff ℝ smoothOrder (jetDirection (n := n) (r := r)) := by
  unfold jetDirection
  have hA : ContDiff ℝ smoothOrder (fun p : JetArgs n (r + 1) => p.2.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + 1) => SpinMap n)
      0).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact (hA.clm_apply (by fun_prop)).prodMk contDiff_const

private theorem smooth_scaledJet {n : ℕ} (r : ℕ) :
    ContDiff ℝ smoothOrder (scaledJet (n := n) r) := by
  induction r with
  | zero => exact smooth_scaledProfile.comp (by fun_prop)
  | succ r ih =>
    exact ((ih.fderiv_right (m := smoothOrder) (by simp)).comp smooth_jetTail).clm_apply
      smooth_jetDirection

private theorem scaledJet_zero {n : ℕ} (r : ℕ) (p : JetArgs n r) (hp : 2 < ‖p.1‖) :
    scaledJet r p = 0 := by
  induction r with
  | zero =>
    change Real.smoothTransition (4 - ‖p.1‖ ^ 2) * _ * _ * _ = 0
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul, zero_mul, zero_mul]
  | succ r ih =>
    have hEq : scaledJet (n := n) r =ᶠ[nhds (jetTail p)] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds hp] with q hq
      exact ih q hq
    change fderiv ℝ (scaledJet r) (jetTail p) (jetDirection p) = 0
    rw [hEq.fderiv_eq, fderiv_fun_const]
    rfl

private theorem scaledJet_bound (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : JetArgs n r), p.2.1 ∈ Icc (0 : ℝ) (1 / 2) →
      ‖p.2.2.1‖ ≤ 1 → (∀ i, ‖p.2.2.2 i‖ ≤ 1) → ‖scaledJet r p‖ ≤ C := by
  let s : Set (JetArgs n r) := closedBall 0 2 ×ˢ Icc 0 (1 / 2) ×ˢ
    closedBall 0 1 ×ˢ Set.univ.pi (fun _ => closedBall 0 1)
  have hs : IsCompact s :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ => isCompact_closedBall _ _)))
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (smooth_scaledJet r).continuous.continuousOn
  refine ⟨max 1 B, by positivity, fun p hε hv hA => ?_⟩
  by_cases hz : ‖p.1‖ ≤ 2
  · refine (hB p ⟨?_, hε, ?_, ?_⟩).trans (le_max_right _ _)
    · simpa using hz
    · simpa using hv
    · exact fun i _ => by simpa using hA i
  · rw [scaledJet_zero r p (lt_of_not_ge hz), norm_zero]
    positivity

/-- An ambient extension of a differentiated one-site density. The normalizer is
constant in both spin variables on the sphere. -/
def oneSiteJet {n : ℕ} (ε N : ℝ) (w : List (SpinMap n)) (p : Amb n × Amb n) : ℝ :=
  (ε ^ w.length)⁻¹ * scaledJet w.length (ε⁻¹ • (p.1 - p.2), ε, p.2, w.get) / N

theorem smooth_oneSiteJet {n : ℕ} (ε N : ℝ) (w : List (SpinMap n)) :
    ContDiff ℝ smoothOrder (oneSiteJet ε N w) := by
  unfold oneSiteJet
  have hz : ContDiff ℝ smoothOrder (fun p : Amb n × Amb n => ε⁻¹ • (p.1 - p.2)) :=
    (contDiff_fst.sub contDiff_snd).const_smul ε⁻¹
  have hp : ContDiff ℝ smoothOrder (fun p : Amb n × Amb n => (ε⁻¹ • (p.1 - p.2),
      ε, p.2, w.get)) := hz.prodMk (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const))
  exact ((contDiff_const.mul ((smooth_scaledJet w.length).comp hp)).div_const N)

theorem oneSiteJet_nil {n : ℕ} {ε : ℝ} (hε : 0 < ε) (o e v : Sph n) :
    oneSiteJet (n := n) ε (∫ q, zonalProfile ε o q ∂sphUnif n) [] (e, v) = zonalDensity ε e v := by
  rw [zonalDensity, ← normalizer_eq ε o e]
  simpa only [oneSiteJet, List.length_nil, pow_zero, inv_one, one_mul, scaledJet] using
    congrArg (fun a => a / ∫ q, zonalProfile ε o q ∂sphUnif n) (scaledProfile_eq hε e v)

theorem oneSiteJet_cons {n : ℕ} {ε : ℝ} (hε : 0 < ε) (N : ℝ)
    (A : SpinMap n) (w : List (SpinMap n)) (e v : Amb n) :
    fderiv ℝ (fun u => oneSiteJet ε N w (u, v)) e (A e) =
      oneSiteJet ε N (A :: w) (e, v) := by
  let φ := fun u : Amb n => (ε⁻¹ • (u - v), ε, v, w.get)
  let L : Amb n →L[ℝ] JetArgs n w.length :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ (Amb n)).prod 0
  have hφ : HasFDerivAt φ L e :=
    (((hasFDerivAt_id e).sub_const v).const_smul ε⁻¹).prodMk (hasFDerivAt_const _ _)
  have h' := ((smooth_scaledJet (n := n) w.length).differentiable (by simp) (φ e)).hasFDerivAt
  have h := (h'.comp e hφ).const_mul ((ε ^ w.length)⁻¹ * N⁻¹)
  change fderiv ℝ (fun u => (ε ^ w.length)⁻¹ * scaledJet w.length (φ u) / N) e (A e) = _
  simp only [div_eq_mul_inv, mul_right_comm ((ε ^ w.length)⁻¹)] at *
  have hf : fderiv ℝ (fun u => (ε ^ w.length)⁻¹ * N⁻¹ * scaledJet w.length (φ u)) e =
      ((ε ^ w.length)⁻¹ * N⁻¹) • (fderiv ℝ (scaledJet w.length) (φ e)).comp L := h.fderiv
  rw [hf]
  let p : JetArgs n (w.length + 1) := (ε⁻¹ • (e - v), ε, v, (A :: w).get)
  have htail : jetTail p = φ e := rfl
  have hdir : jetDirection p = (A e, 0) := by
    have hv : v + ε • (ε⁻¹ • (e - v)) = e := by
      rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      abel
    change (A (v + ε • (ε⁻¹ • (e - v))), 0) = _
    rw [hv]
  have hL : L (A e) = ε⁻¹ • jetDirection p := by
    rw [hdir]
    simp [L, Prod.smul_mk]
    exact (smul_zero (A := ℝ × Amb n × (Fin w.length → SpinMap n)) (ε⁻¹ : ℝ)).symm
  change ((ε ^ w.length)⁻¹ * N⁻¹) * fderiv ℝ (scaledJet w.length) (φ e) (L (A e)) =
    (ε ^ (w.length + 1))⁻¹ *
      fderiv ℝ (scaledJet w.length) (jetTail p) (jetDirection p) / N
  rw [← htail, hL, map_smul, smul_eq_mul, pow_succ, mul_inv_rev]
  ring

theorem oneSiteJet_pointwise (n r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : List (SpinMap n)), w.length = r →
      (∀ A ∈ w, ‖A‖ ≤ 1) → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (N : ℝ), 0 < N → ∀ e v : Sph n,
        ‖oneSiteJet ε N w (e, v)‖ ≤
          (closedBall e (2 * ε)).indicator (fun _ => B / ε ^ r / N) v := by
  obtain ⟨B, hB, hb⟩ := scaledJet_bound n r
  refine ⟨B, hB, fun w hw hA ε hε hε' N hN e v => ?_⟩
  let p : JetArgs n w.length := (ε⁻¹ • ((e : Amb n) - (v : Amb n)), ε, v, w.get)
  have hdist : ‖p.1‖ = dist e v / ε := by
    change ‖ε⁻¹ • ((e : Amb n) - (v : Amb n))‖ = dist (e : Amb n) (v : Amb n) / ε
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), dist_eq_norm, div_eq_mul_inv,
      mul_comm]
  change ‖(ε ^ w.length)⁻¹ * scaledJet w.length p / N‖ ≤ _
  by_cases hv : v ∈ closedBall e (2 * ε)
  · rw [Set.indicator_of_mem hv, norm_div, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (ε ^ w.length)⁻¹),
      Real.norm_of_nonneg hN.le, ← hw, div_eq_inv_mul B (ε ^ w.length)]
    gcongr
    subst r
    exact hb p ⟨hε.le, hε'⟩ (by simp [p]) fun i => hA _ (List.get_mem w i)
  · rw [Set.indicator_of_notMem hv, scaledJet_zero w.length p, mul_zero, zero_div, norm_zero]
    rw [hdist, lt_div_iff₀ hε]
    simpa [mem_closedBall, dist_comm v e] using hv

end

end SigmaModel.Bg.Zonal





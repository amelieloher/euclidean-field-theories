module

public import SigmaModel.Proofs.Spin.Smoothing.Averaging
public import SigmaModel.Proofs.Spin.Smoothing.DensityRatio
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Words

/-!
# Derivative estimates for the signed smoothing remainder

Average the entire rough patch action and subtract its explicit part afterward.
This permits the Taylor estimate at L3282–L3285 to use only derivatives of the
true action. The explicit part contributes its small variation to the six jets.
-/

public section

open MeasureTheory

namespace SigmaModel.SpinSmoothing

open Bg ZonalWeighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
private theorem near_zonal_ae (q : Config ι n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∀ᵐ v ∂zonalProductLaw q ε, ∀ x, dist (q x) (v x) ≤ 2 * ε := by
  filter_upwards [zonalProductLaw_ae_cap q hε hε'] with v hv
  intro x
  have hx := hv x
  have hp := norm_sq_proj (q x) (v x : Amb n)
  rw [norm_eq_of_mem_sphere, one_pow] at hp
  have hy := (hx.2 : ‖spinProj (q x : Amb n) (v x : Amb n)‖ < ε).le
  have hs := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hd := dist_sq_sph (q x) (v x)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [mul_nonneg hx.1.le (show 0 ≤ 1 - height (q x) (v x) by
    linarith [sq_nonneg (dist (q x) (v x))])]

omit [DecidableEq ι] in
private theorem zonal_variation (q : Config ι n) {ε E : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {F : Config ι n → ℝ} (hF : Continuous F)
    (hvar : ∀ v, (∀ x, dist (q x) (v x) ≤ 2 * ε) → |F v - F q| ≤ E) :
    |zonalAverage ε F q - F q| ≤ E := by
  let μ := zonalProductLaw q ε
  have : IsProbabilityMeasure μ := zonalProductLaw_probability q hε hε'
  have hi : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [zonalAverage_eq_integral q hε hε']
  have he : (∫ v, (F v - F q) ∂μ) = (∫ v, F v ∂μ) - F q := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  change |(∫ v, F v ∂μ) - F q| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  have hs : ∀ᵐ v ∂μ, ‖F v - F q‖ ≤ E := by
    filter_upwards [near_zonal_ae q hε hε'] with v hv
    simpa only [Real.norm_eq_abs] using hvar v hv
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hs

private theorem rotWord_smooth_top (w : LocWord ι n) {F : (ι → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons a w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator a.1 a.2).contDiff

theorem rotWord_sub (w : LocWord ι n) {F G : (ι → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G) (v : ι → Amb n) :
    rotWord w (fun p => F p - G p) v = rotWord w F v - rotWord w G v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    have hf := ((rotWord_smooth_top w hF).differentiable (by simp)).differentiableAt (x := v)
    have hg := ((rotWord_smooth_top w hG).differentiable (by simp)).differentiableAt (x := v)
    change (fderiv ℝ (rotWord w (fun p => F p - G p)) v) _ = _
    rw [funext ih, fderiv_fun_sub hf hg, sub_apply]
    rfl

theorem main_zonal_variation (M : (ι → Amb n) → ℝ) (hM : ContDiff ℝ (⊤ : ENat) M)
    (w : LocWord ι n) (B : ℝ) (hB : 0 ≤ B)
    (hJet : ∀ q : Config ι n, ∀ x A, SpinSkew A → ‖A‖ ≤ 1 →
      |rotWord ((x, A) :: w) M (ambientConfig q)| ≤ B)
    (q : Config ι n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    |zonalAverage ε (rotWord w M ∘ ambientConfig) q - rotWord w M (ambientConfig q)| ≤
      8 * B * ε * Fintype.card ι := by
  have hs := rotWord_smooth_top w hM
  apply zonal_variation q hε (by linarith)
  · exact hs.continuous.comp
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  · intro v hv
    have he := action_patch_variation (rotWord w M) (hs.differentiable (by simp)) hB hJet
      (show 0 < 2 * ε by positivity) (show 2 * ε ≤ 1 / 2 by linarith) Finset.univ q v
      (by simp) (fun x _ => hv x)
    simpa only [Function.comp_apply, Finset.card_univ, mul_assoc, mul_left_comm, mul_comm] using
      (he.trans_eq (by ring : 4 * B * (2 * ε) * (Fintype.card ι : ℝ) =
        8 * B * ε * Fintype.card ι))

/-- Form one dilated action and control the derivatives after subtracting the main action. -/
theorem smooth_patch_once (n : ℕ) (hn : 0 < n) :
    ∃ C : ℕ → ℝ, (∀ r, 0 < C r) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {ε L B : ℝ}
        (M F : (ι → Amb n) → ℝ) (H : ℕ → ℝ),
        0 < ε → ε ≤ 1 / 4 → 0 ≤ L → 0 ≤ B →
        ContDiff ℝ (⊤ : ENat) M → ContDiff ℝ 6 F →
        (∀ q : Config ι n, ‖(M + F) (ambientConfig q)‖ ≤ L) →
        (∀ q : Config ι n, ∀ g, (M + F) (ambientConfig (rotConfig g q)) =
          (M + F) (ambientConfig q)) →
        (∀ q : Config ι n, ∀ w : LocWord ι n, w.IsUnit → w.length ≤ 6 →
          ‖rotWord w F (ambientConfig q)‖ ≤ H w.length) →
        (∀ q : Config ι n, ∀ w : LocWord ι n, w.IsUnit → w.length ≤ 7 →
          |rotWord w M (ambientConfig q)| ≤ B) →
        ∃ G : (ι → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) G ∧
          (∀ q : Config ι n, G (ambientConfig q) = zonalAverage ε ((M + F) ∘ ambientConfig) q) ∧
          (∀ q : Config ι n, ∀ g, G (ambientConfig (rotConfig g q)) = G (ambientConfig q)) ∧
          (∀ (w : LocWord ι n) (q : Config ι n), w.IsUnit →
            ‖rotWord w G (ambientConfig q)‖ ≤ C w.length * L / ε ^ w.length) ∧
          ∀ (w : LocWord ι n) (q : Config ι n), w.IsUnit → w.length ≤ 6 →
            ‖rotWord w (fun v => G v - M v) (ambientConfig q)‖ ≤
              H w.length + 8 * B * ε * Fintype.card ι := by
  obtain ⟨C, hC, hsmooth⟩ := ZonalSmoothing.proof n hn
  refine ⟨C, hC, ?_⟩
  intro ι _ _ ε L B M F H hε hεsmall hL hB hM hF hval hinv hfJet hmJet
  have hε' : ε ≤ 1 / 2 := by linarith
  have hMF : ContDiff ℝ 6 (M + F) := (hM.of_le (by simp)).add hF
  have hc : Continuous (ambientConfig : Config ι n → ι → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  obtain ⟨G, hG, htrace, hJets⟩ :=
    hsmooth ε L ((M + F) ∘ ambientConfig) hε hε' hL
      (hMF.continuous.comp hc).stronglyMeasurable hval
  refine ⟨G, hG, htrace, fun q g => ?_, fun w q hw => hJets w hw q, ?_⟩
  · rw [htrace, htrace]
    exact zonalAverage_invariant hn hε hε' (hMF.continuous.comp hc).stronglyMeasurable hinv q g
  · intro w q hw hlen
    have hAdd (v : ι → Amb n) : rotWord w (M + F) v = rotWord w M v + rotWord w F v := by
      induction w generalizing v with
      | nil => rfl
      | cons a w ih =>
        have hLen' : 1 + w.length ≤ 6 := by simpa [Nat.add_comm] using hlen
        have hf := (RotationWords.contDiff_rotWord w F 1
          (hF.of_le (by exact_mod_cast hLen'))).differentiable (by norm_num)
        have hm := ((rotWord_smooth_top w hM).differentiable (by simp))
        change fderiv ℝ (rotWord w (M + F)) v (siteGenerator a.1 a.2 v) = _
        rw [funext (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) (by omega)),
          fderiv_fun_add (hm.differentiableAt) (hf.differentiableAt),
          add_apply]
        rfl
    rw [rotWord_sub w hG hM, ZonalSmoothingCommutes.proof n hn ε 6 (M + F) G hε hε'
      hMF (hG.of_le (by simp)) htrace w hlen (fun a ha => (hw a ha).1) q]
    have hvar := main_zonal_variation M hM w B hB
      (fun v x A hs hA => hmJet v ((x, A) :: w)
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨hs, hA⟩
          · exact hw a ha) (by simpa using Nat.succ_le_succ hlen)) q hε hεsmall
    let μ := zonalProductLaw q ε
    have : IsProbabilityMeasure μ := zonalProductLaw_probability q hε hε'
    have hiM := ((rotWord_smooth_top w hM).continuous.comp hc).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    have hFdiff := RotationWords.contDiff_rotWord w F 0 (hF.of_le (by simpa using hlen))
    have hiF := (hFdiff.continuous.comp hc).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    rw [ZonalWeighted.zonalAverage_eq_integral q hε hε']
    simp_rw [Function.comp_apply, hAdd]
    have he := integral_add hiM hiF
    change (∫ v, rotWord w M (ambientConfig v) + rotWord w F (ambientConfig v) ∂μ) =
      (∫ v, rotWord w M (ambientConfig v) ∂μ) +
        ∫ v, rotWord w F (ambientConfig v) ∂μ at he
    rw [he, add_sub_right_comm, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa [measureReal_def, μ] using
        norm_integral_le_of_norm_le_const (μ := μ)
          (.of_forall fun v => hfJet v w hw hlen)
    · rw [← ZonalWeighted.zonalAverage_eq_integral q hε hε', Real.norm_eq_abs]
      exact hvar

end SigmaModel.SpinSmoothing

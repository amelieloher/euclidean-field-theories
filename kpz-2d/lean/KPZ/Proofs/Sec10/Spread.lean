module

public import KPZ.Statements.Sec10.Contrast
public import KPZ.Statements.Sec10.Stationary
public import KPZ.Statements.Sec10.Localisation
public import KPZ.Statements.Foundations.GeneralGaussian
import KPZ.Proofs.Sec10.Spread.Gradient
import KPZ.Proofs.Sec10.Spread.Increment
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct

/-!
# Lemma 10.7, spread of the mean of the maximiser

The lower bound for the once-smoothed increment from the proof of Lemma 10.7
is compared with the increment after smoothing at time `b`, as in the proof of Lemma 10.7.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Spread Foundations

/-- Lemma 10.7. -/
public theorem maximiserMeanSpread_of (h1 : IndependentFutureContrast.Stmt)
    (h2 : StationaryHeightBounds.Stmt) (h3 : StationaryPathLocalisation.Stmt) : MaximiserMeanSpread.Stmt := by
  intro η Cw hCw
  obtain ⟨K₁, T₀, c, D, hK₁, hT₀, hc, hD, hinc⟩ :=
    stationary_increment_lower h1 h2 h3 η Cw hCw
  obtain ⟨K₂, hK₂, hheight⟩ := h2 η Cw hCw
  obtain ⟨C, hC, hheight⟩ := hheight 1 le_rfl
  obtain ⟨δ, a, _, hδ, _, ha, _, hgrow⟩ := sizeGrows η Cw hCw
  obtain ⟨G, hG, hupper⟩ := growth_linear η Cw hCw
  let M := 1 + 4 * C / c
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  let κ := (max 1 (M / a)) ^ δ⁻¹
  have hκ : 1 ≤ κ := Real.one_le_rpow (le_max_left _ _) (inv_nonneg.mpr hδ.le)
  have hMκ : M ≤ a * κ ^ δ := by
    unfold κ
    rw [Real.rpow_inv_rpow (le_trans zero_le_one (le_max_left _ _)) hδ.ne']
    have hh := (div_le_iff₀ ha).1 (le_max_right (1 : ℝ) (M / a))
    simpa only [mul_comm] using hh
  let L := 2 * G * κ
  let K := max K₁ K₂ * L
  let c' := c / (8 * D * L)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hG) hκ
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (hK₁.trans (le_max_left _ _)) hL
  have hc' : 0 < c' := div_pos hc
    (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hD)) (zero_lt_one.trans_le hL))
  refine ⟨K, T₀, c', hK, hT₀, hc', ?_⟩
  intro l hl8 hlt Ω _ P _ ξ hξ d v hwin μ hμ b hb hper
  let := hμ.1
  let A := twoEndedGrowthSize η d v P ξ
  let r := growthRadius η d v P ξ
  let s := κ * b
  have hb2 := hT₀.trans hb
  have hb1 : 1 ≤ b := by linarith
  have hbp : 0 < b := by linarith
  have hbs : b ≤ s := le_mul_of_one_le_left hbp.le hκ
  have hs : T₀ ≤ s := hb.trans hbs
  have hAb := growth_one_le η d v P ξ b
  have hAbp : 0 < A b := zero_lt_one.trans_le hAb
  have hrb : 0 ≤ r b := Real.sqrt_nonneg _
  have hAs : A b ≤ A s := by
    have hh := (hgrow Ω P ξ hξ d v hwin b s hb2 hbs).1
    have he : s / b = κ := by unfold s; field_simp
    rw [he] at hh
    simpa only [one_mul] using (le_div_iff₀ hAbp).1 (hM.trans (hMκ.trans hh))
  have hAsLarge : 4 * C * A b ≤ c * A s := by
    have hh := (hgrow Ω P ξ hξ d v hwin b s hb2 hbs).1
    have he : s / b = κ := by unfold s; field_simp
    rw [he] at hh
    have h := (le_div_iff₀ hAbp).1 (hMκ.trans hh)
    have h' : (4 * C / c) * A b ≤ A s := by
      exact (mul_le_mul_of_nonneg_right (show 4 * C / c ≤ M by unfold M; linarith) hAbp.le).trans h
    exact (div_le_iff₀ hc).1 (by rwa [div_mul_eq_mul_div] at h') |>.trans_eq (mul_comm _ _)
  have hscale {t : ℝ} (hbt : b ≤ t) (ht : t ≤ s + 1) : r t ≤ L * r b := by
    have he := (hupper Ω P ξ hξ d v hwin b t hb2 hbt).2
    have hr : t / b ≤ 2 * κ := by
      apply (div_le_iff₀ hbp).2
      have hh : 1 ≤ κ * b := one_le_mul_of_one_le_of_one_le hκ hb1
      unfold s at ht
      linarith
    refine he.trans ?_
    unfold L
    calc
      G * (t / b) * r b ≤ G * (2 * κ) * r b := by gcongr
      _ = _ := by ring
  have hKl {t : ℝ} (hbt : b ≤ t) (ht : t ≤ s + 1) : K₁ * r t ≤ l.toReal := by
    refine le_trans ?_ hper
    change _ ≤ max K₁ K₂ * L * r b
    rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) (hscale hbt ht) (Real.sqrt_nonneg _)
      (zero_le_one.trans (hK₁.trans (le_max_left _ _)))
  have hK₂l : K₂ * r b ≤ l.toReal := by
    refine le_trans ?_ hper
    change _ ≤ max K₁ K₂ * L * r b
    apply mul_le_mul_of_nonneg_right _ hrb
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans (hK₁.trans (le_max_left _ _))) hL)
  obtain ⟨z, hz, hlow⟩ := hinc l hl8 hlt Ω P ξ hξ d v hwin μ hμ s hs
    (hKl hbs (by linarith)) (hKl (by linarith) le_rfl)
  let J (u : ℝ) (h : Height) := |smoothedHeight u h 0 - smoothedHeight u h z|
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hwin.d_le_one).trans (by norm_num : ENNReal.ofReal 1 ≤ 8)).trans hl8
  have hl := (ENNReal.ofReal_pos.2 hwin.d_pos).trans_le hdl
  obtain ⟨W, mW, Q, ζ, hQ, hζ⟩ := StationaryProof.exists_regular l hl
  let := mW
  let := hQ
  let ζ' : NoiseSpace l → Height × W → ℝ := fun f q => ζ f q.2
  have hζ' := hζ.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := Q))
  have hind : Indep (MeasurableSpace.comap (Prod.fst : Height × W → Height) inferInstance)
      (noiseSigma ζ' (Ici 0 ×ˢ univ)) (μ.prod Q) :=
    indep_of_indep_of_le_right
      ((IndepFun_iff_Indep _ _ _).1 (show IndepFun (Prod.fst : Height × W → Height)
        Prod.snd (μ.prod Q) from indepFun_prod (X := id) (Y := id) measurable_id measurable_id))
      (noise_projection_le hζ.toIsWhiteNoise Prod.snd _)
  have hsmooth (y : Plane) :
      Integrable (fun h : Height => smoothedHeight b h y - smoothedHeight 1 h y) μ ∧
        ∫ h : Height, |smoothedHeight b h y - smoothedHeight 1 h y| ∂μ ≤ C * A b := by
    have hh := (hheight l hl8 hlt Ω P ξ hξ (Height × W) (μ.prod Q) ζ' hζ' d v hwin μ hμ
      Prod.fst measurable_fst (measurePreserving_fst (μ := μ) (ν := Q)).map_eq hind y).2
      0 b le_rfl hb1 (by simpa only [max_eq_left hb2, max_eq_right hbp.le] using hK₂l)
    simp only [max_eq_left hb2, max_eq_right hbp.le, flow_at_zero, mul_zero,
      sub_zero, ENNReal.ofReal_one] at hh
    let F (h : Height) := smoothedHeight b h y - smoothedHeight 1 h y
    have hF : Measurable F := (measurable_smooth measurable_id b y).sub (measurable_smooth measurable_id 1 y)
    have hm := (measurePreserving_fst (μ := μ) (ν := Q))
    have hh' := abs_integral_bound (mul_nonneg hC.le hAbp.le) hh.1 hh.2
    have he := integral_map (μ := μ.prod Q) (f := fun h => |F h|) hm.measurable.aemeasurable
      (continuous_abs.measurable.comp hF).aestronglyMeasurable
    rw [hm.map_eq] at he
    exact ⟨(hm.integrable_comp hF.aestronglyMeasurable).1 hh'.1, he.trans_le hh'.2⟩
  obtain ⟨U, k, _, hm⟩ := smoothedHeightMixing l hl hlt
  have hJi (u : ℝ) (hu : 1 ≤ u) : Integrable (J u) μ := by
    have hJ : Measurable (J u) := continuous_abs.measurable.comp
      ((measurable_smooth measurable_id u 0).sub (measurable_smooth measurable_id u z))
    refine (integrable_const (U * Real.exp (-k * u))).mono' hJ.aestronglyMeasurable ?_
    filter_upwards [hμ.2.1] with h hh
    change ‖J u h‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (hm u hu h hh.1 0 z).1
  have hupper' : (∫ h, J 1 h ∂μ) ≤ 2 * C * A b + ∫ h, J b h ∂μ := by
    let F (y : Plane) (h : Height) := |smoothedHeight b h y - smoothedHeight 1 h y|
    have hf (y : Plane) : Integrable (F y) μ := (hsmooth y).1.abs
    calc
      _ ≤ ∫ h, (F 0 h + F z h) + J b h ∂μ := by
        apply integral_mono (hJi 1 le_rfl) (((hf 0).add (hf z)).add (hJi b hb1))
        intro h
        simp only [Pi.add_apply, J, F]
        have h₀ := abs_sub_le (smoothedHeight 1 h 0) (smoothedHeight b h 0) (smoothedHeight 1 h z)
        have h₁ := abs_sub_le (smoothedHeight b h 0) (smoothedHeight b h z) (smoothedHeight 1 h z)
        rw [abs_sub_comm (smoothedHeight 1 h 0) (smoothedHeight b h 0)] at h₀
        linarith
      _ ≤ _ := by
        have he := integral_add ((hf 0).add (hf z)) (hJi b hb1)
        simp only [Pi.add_apply] at he
        rw [he, integral_add (hf 0) (hf z)]
        linarith [(hsmooth 0).2, (hsmooth z).2]
  have hUpper := averaged_segment hwin.d_pos hwin.v_pos.le hl hdl hlt hμ stationaryInvariance hb1 z
    (by simpa only [J, abs_sub_comm] using hJi b hb1)
  have hUpper' : (∫ h, J b h ∂μ) ≤ ‖z‖ / b * ∫ h, ‖meanDisplacement b h 0‖ ∂μ := by
    simpa only [J, abs_sub_comm] using hUpper
  obtain ⟨hii, him⟩ := integrable_mean hl hlt hμ hb1
  let I := ∫ h, ‖meanDisplacement b h 0‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
  have hneed : c / 2 * A s ≤ ‖z‖ / b * I := by
    change c * A s ≤ ∫ h, J 1 h ∂μ at hlow
    change _ ≤ ‖z‖ / b * I at hUpper'
    linarith
  have hzUpper : ‖z‖ ≤ 4 * D * L * r b := by
    rw [hz]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hscale (by linarith) le_rfl)
      (show 0 ≤ 4 * D by positivity)
  have h₀ : (c / 2 * A s) * b ≤ ‖z‖ * I := by
    apply (le_div_iff₀ hbp).1
    rwa [mul_div_right_comm]
  have hr_sq : r b ^ 2 = b * A b := Real.sq_sqrt (mul_nonneg hbp.le hAbp.le)
  have hrp : 0 < r b := Real.sqrt_pos.2 (mul_pos hbp hAbp)
  have h₁ : c / 2 * r b ^ 2 ≤ 4 * D * L * r b * I := by
    rw [hr_sq]
    calc
      _ = (c / 2 * A b) * b := by ring
      _ ≤ (c / 2 * A s) * b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAs (by positivity)) hbp.le
      _ ≤ _ := h₀.trans (mul_le_mul_of_nonneg_right hzUpper hI)
  have h₂ : c' * r b ≤ I := by
    unfold c'
    have hp : 0 < 4 * D * L := by
      exact mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hD)) (zero_lt_one.trans_le hL)
    have h₃ : c / 2 * r b ≤ 4 * D * L * I := by
      apply le_of_mul_le_mul_right _ hrp
      convert h₁ using 1 <;> ring
    calc
      _ = (c / 2 * r b) / (4 * D * L) := by
        field_simp
        ring
      _ ≤ _ := (div_le_iff₀ hp).2 (h₃.trans_eq (mul_comm _ _))
  refine ⟨hii, ?_, ?_⟩
  · simpa only [meanDisplacement, sub_zero] using him
  · simpa only [I, meanDisplacement, sub_zero] using h₂

end KPZ

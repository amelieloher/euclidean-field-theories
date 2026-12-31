module

import KPZ.Proofs.Foundations.Splice
public import KPZ.Proofs.Sec10.Spread.Stationary
import KPZ.Proofs.Sec10.Spread.Comparison
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct
import KPZ.Proofs.Sec05.ContactSquare.Separation

/-! The lower bound on the once-smoothed stationary increment, the proof of Lemma 10.7. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Spread

open Foundations

private theorem probability_le_capped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {c : ℝ} (hc : 0 ≤ c) (hp : ENNReal.ofReal c ≤ P {q | 1 < f q - g q}) :
    c ≤ ∫ q, cappedDist (f q) (g q) ∂P := by
  let S : Set Ω := {q | 1 < f q - g q}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hf.sub hg)
  have he : ∫ q, S.indicator (fun _ => (1 : ℝ)) q ∂P = (P S).toReal := by
    rw [integral_indicator hS, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ]
  calc
    c ≤ (P S).toReal := by
      rw [← ENNReal.toReal_ofReal hc]
      exact ENNReal.toReal_mono (measure_ne_top P S) hp
    _ ≤ _ := by
      rw [← he]
      apply integral_mono ((integrable_const 1).indicator hS) (integrable_cappedDist hf hg)
      intro q
      by_cases h : q ∈ S
      · rw [indicator_of_mem h]
        change 1 ≤ min 1 |f q - g q|
        exact le_min le_rfl ((show 1 < f q - g q from h).le.trans (le_abs_self _))
      · rw [indicator_of_notMem h]
        exact cappedDist_nonneg _ _

public theorem stationary_increment_lower
    (h1 : IndependentFutureContrast.Stmt) (h2 : StationaryHeightBounds.Stmt)
    (h3 : StationaryPathLocalisation.Stmt) (η : Mollifier) (Cw : ℝ) (hw : 1 ≤ Cw) :
    ∃ K T₀ c D : ℝ, 1 ≤ K ∧ 2 ≤ T₀ ∧ 0 < c ∧ 1 ≤ D ∧
      ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ d v, TwoSidedWindow Cw d v → ∀ μ, IsStationaryLaw η d v l μ →
      ∀ s : ℝ, T₀ ≤ s → K * growthRadius η d v P ξ s ≤ l.toReal →
        K * growthRadius η d v P ξ (s + 1) ≤ l.toReal →
        ∃ z : Plane, ‖z‖ = 4 * D * growthRadius η d v P ξ (s + 1) ∧
          c * twoEndedGrowthSize η d v P ξ s ≤
            ∫ h : Height, |smoothedHeight 1 h 0 - smoothedHeight 1 h z| ∂μ := by
  obtain ⟨K₁, T₀, c, hK₁, hT₀, hc, hcontrast⟩ := h1 η Cw hw
  obtain ⟨K₂, _, hheight⟩ := h2 η Cw hw
  obtain ⟨C₂, hC₂, hheight⟩ := hheight 1 le_rfl
  obtain ⟨K₃, _, hpath⟩ := h3 η Cw hw
  obtain ⟨C₃, hC₃, hpath⟩ := hpath 1 le_rfl
  obtain ⟨_, _, hpath⟩ := hpath 1 le_rfl
  obtain ⟨G, hG, hgrowth⟩ := growth_linear η Cw hw
  let D := max 1 (128 * C₃ / c)
  let L := 1 + 192 * C₂ * G / c
  have hD : 1 ≤ D := le_max_left _ _
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hLp : 0 < L := by dsimp [L]; positivity
  have htailSmall : C₃ / D ≤ c / 128 := by
    apply (div_le_iff₀ hDp).2
    have hh := (div_le_iff₀ hc).1 (le_max_right (1 : ℝ) (128 * C₃ / c))
    change 128 * C₃ ≤ D * c at hh
    nlinarith
  have hLsmall : 3 * C₂ * G / L ≤ c / 64 := by
    apply (div_le_iff₀ hLp).2
    have he : c * L = c + 192 * C₂ * G := by unfold L; field_simp
    nlinarith
  let K := max K₁ (max K₂ (max K₃ (8 * D)))
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨K, T₀, c / 4, D, hK, hT₀, by positivity, hD, ?_⟩
  intro l hl8 hlt Ω _ P _ ξ hξ d v hwin μ hμ s hs hKs hKu
  let := hμ.1
  let A := twoEndedGrowthSize η d v P ξ s
  let r := growthRadius η d v P ξ (s + 1)
  have hs2 := hT₀.trans hs
  have hs0 : 0 < s := by linarith
  have hA := growth_one_le η d v P ξ s
  have hAp := zero_lt_one.trans_le hA
  have hr := radius_ge_one η d v P ξ (t := s + 1) (by linarith)
  have hds := hwin.d_pos
  have hvs := hwin.v_pos.le
  have hdl : ENNReal.ofReal d ≤ l :=
    ((ENNReal.ofReal_le_ofReal hwin.d_le_one).trans (by norm_num : ENNReal.ofReal 1 ≤ 8)).trans hl8
  have hl := (ENNReal.ofReal_pos.2 hds).trans_le hdl
  have hK1s : K₁ * growthRadius η d v P ξ s ≤ l.toReal := (mul_le_mul_of_nonneg_right (show K₁ ≤ K from le_max_left _ _)
    (Real.sqrt_nonneg _)).trans hKs
  have hK2s : K₂ * growthRadius η d v P ξ s ≤ l.toReal := (mul_le_mul_of_nonneg_right
    (show K₂ ≤ K from (le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)).trans hKs
  have hK2u : K₂ * growthRadius η d v P ξ (s + 1) ≤ l.toReal := (mul_le_mul_of_nonneg_right
    (show K₂ ≤ K from (le_max_left _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)).trans hKu
  have hK3u : K₃ * growthRadius η d v P ξ (s + 1) ≤ l.toReal := (mul_le_mul_of_nonneg_right (show K₃ ≤ K from
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.sqrt_nonneg _)).trans hKu
  obtain ⟨W, mW, Q, ζ, hQ, hζ⟩ := StationaryProof.exists_regular l hl
  let := mW
  let := hQ
  let ζ' : NoiseSpace l → Height × W → ℝ := fun f q => ζ f q.2
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Plane)
  have hζ' := hζ.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := Q))
  have hind : Indep (MeasurableSpace.comap (Prod.fst : Height × W → Height) inferInstance)
      (noiseSigma ζ' S) (μ.prod Q) :=
    indep_of_indep_of_le_right
      ((IndepFun_iff_Indep _ _ _).1 (show IndepFun (Prod.fst : Height × W → Height)
        Prod.snd (μ.prod Q) from indepFun_prod (X := id) (Y := id) measurable_id measurable_id))
      (noise_projection_le hζ.toIsWhiteNoise Prod.snd _)
  let a := velocity η d v P ξ * s
  let X := centeredMassHeight η d v ζ s A a
  have hX (y : Plane) := measurable_centeredMassHeight (η := η) hds hvs hdl hlt hζ hs0.le A a y
  have hM (y : Plane) : Integrable (X y) (μ.prod Q) ∧
      ∫ p, |X y p| ∂μ.prod Q ≤ 3 * C₂ * G := by
    have hh := (hheight l hl8 hlt Ω P ξ hξ (Height × W) (μ.prod Q) ζ' hζ' d v hwin μ hμ
      Prod.fst measurable_fst (measurePreserving_fst (μ := μ) (ν := Q)).map_eq hind y).2
    have h12 : (1 : ℝ) ≤ 2 := by norm_num
    have hu2 : 2 ≤ s + 1 := by linarith
    have hu0 : 0 ≤ s + 1 := by linarith
    have h₀ := hh s 1 hs0.le le_rfl (by simpa only [max_eq_right h12, max_eq_left hs2] using hK2s)
    have h₁ := hh 0 (s + 1) le_rfl (by linarith) (by
      simpa only [max_eq_left hu2, max_eq_right hu0] using hK2u)
    simp only [max_eq_right h12, max_eq_left hs2] at h₀
    simp only [max_eq_left hu2, max_eq_right hu0, flow_at_zero, mul_zero, sub_zero] at h₁
    have b₀ := abs_integral_bound (mul_nonneg hC₂.le hAp.le)
      (by simpa only [ENNReal.ofReal_one] using h₀.1)
      (by simpa only [ENNReal.ofReal_one] using h₀.2)
    have hAu := growth_one_le η d v P ξ (s + 1)
    have b₁ := abs_integral_bound (mul_nonneg hC₂.le (zero_le_one.trans hAu))
      (by simpa only [ENNReal.ofReal_one] using h₁.1)
      (by simpa only [ENNReal.ofReal_one] using h₁.2)
    have hratio := (hgrowth Ω P ξ hξ d v hwin s (s + 1) hs2 (by linarith)).1
    have hr₂ : (s + 1) / s ≤ 2 := (div_le_iff₀ hs0).2 (by linarith)
    have hAu₂ : twoEndedGrowthSize η d v P ξ (s + 1) ≤ G * 2 * A := by
      refine hratio.trans ?_
      gcongr
    have he (q : Height × W) : X y q =
        ((smoothedHeight 1 (flow η d v ζ' 0 s q.1 q) y - smoothedHeight 1 q.1 y - a) -
        (smoothedHeight (s + 1) q.1 y - smoothedHeight 1 q.1 y)) / A := by
      unfold X centeredMassHeight
      congr 1
      change smoothedHeight 1 (flow η d v ζ' 0 s q.1 q) y - _ - _ = _
      ring
    have heq : X y = _ := funext he
    rw [heq]
    refine ⟨(b₀.1.sub b₁.1).div_const _, ?_⟩
    have hAp' : 0 < A := hAp
    simp only [abs_div, abs_of_pos hAp']
    rw [integral_div]
    refine (div_le_iff₀ hAp).2 ?_
    have hb := integral_mono ((b₀.1.sub b₁.1).abs) (b₀.1.abs.add b₁.1.abs)
      (fun q => abs_sub _ _)
    simp only [Pi.add_apply, Pi.sub_apply] at hb
    rw [integral_add b₀.1.abs b₁.1.abs] at hb
    have hbound := mul_le_mul_of_nonneg_left hAu₂ hC₂.le
    have hbase := mul_le_mul_of_nonneg_left hG (mul_nonneg hC₂.le hAp.le)
    nlinarith [b₀.2, b₁.2, hb]
  let R := D * r
  let z : Plane := PiLp.single 2 (0 : Fin 2) (4 * R)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hD hr
  have hz : ‖z‖ = 4 * R := by
    unfold z
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsep : Disjoint (region l d s R 0) (region l d s R z) := by
    apply region_disjoint
    rw [sub_zero, ContactSquare.torusNorm_eq_norm_of_short, hz]
    · linarith [hwin.d_le_one]
    · rw [hz]
      have h := (mul_le_mul_of_nonneg_right (show 8 * D ≤ K from
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (Real.sqrt_nonneg _)).trans hKu
      have h' : (8 * D) * r ≤ l.toReal := h
      calc
        2 * (4 * R) = (8 * D) * r := by unfold R; ring
        _ ≤ _ := h' 
  have hlocal (y : Plane) : ∃ B : Height × W → ℝ,
      Measurable[(inferInstance : MeasurableSpace Height).prod (noiseSigma ζ (region l d s R y))] B ∧
        ∫ q, cappedDist (X y q) (B q) ∂μ.prod Q ≤ c / 16 := by
    have hp := (hpath l hl8 hlt Ω P ξ hξ (Height × W) (μ.prod Q) ζ' hζ' d v hwin μ hμ
      Prod.fst measurable_fst (measurePreserving_fst (μ := μ) (ν := Q)).map_eq hind).1
      s 1 hs0.le le_rfl (by simpa only [max_eq_left (show 2 ≤ s + 1 by linarith)] using hK3u) y
    obtain ⟨ν, hν, hνeq, _, htail⟩ := hp
    have htt := htail D hD
    simp only [max_eq_left (show 2 ≤ s + 1 by linarith), Real.rpow_neg_one, ← div_eq_mul_inv] at htt
    obtain ⟨B, hB, he⟩ := confined_approximation hds hvs hdl hlt hζ (hμ.2.1.mono fun _ h => h.1)
      hs0 hA hLp a R y ν hνeq (div_nonneg hC₃.le hDp.le) htt (hM y).1
    refine ⟨B, hB, he.trans ?_⟩
    have hh := div_le_div_of_nonneg_right (hM y).2 hLp.le
    linarith
  obtain ⟨B, hB, hBerr⟩ := hlocal 0
  obtain ⟨C, hC, hCerr⟩ := hlocal z
  let shift (h : Height) := (smoothedHeight (s + 1) h z - smoothedHeight (s + 1) h 0) / A
  have hshift : Measurable shift :=
    ((measurable_smooth measurable_id (s + 1) z).sub (measurable_smooth measurable_id (s + 1) 0)).div_const _
  have hBC (h : Height) : IndepFun (fun ω => B (h, ω)) (fun ω => C (h, ω) + shift h) Q := by
    apply (IndepFun_iff_Indep _ _ _).2
    apply indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (Foundations.retained_indep hζ.toIsWhiteNoise hsep) ?_) ?_
    · exact (hC.comp measurable_prodMk_left |>.add measurable_const).comap_le
    · exact (hB.comp measurable_prodMk_left).comap_le
  have hBamb := hB.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
    (Regional.noiseSigma_le hζ.toIsWhiteNoise))) le_rfl
  have hCamb := hC.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
    (Regional.noiseSigma_le hζ.toIsWhiteNoise))) le_rfl
  have hcomp := averaged_comparison (hX 0) (hX z) hBamb hCamb hshift hBC hBerr hCerr
  let Q₂ := μ.prod (Q.prod Q)
  let ζ₁ (f : NoiseSpace l) (q : Height × (W × W)) := ζ f q.2.1
  let ζ₂ (f : NoiseSpace l) (q : Height × (W × W)) := ζ f q.2.2
  have hπ := (measurePreserving_snd (μ := μ) (ν := Q.prod Q))
  have hπ₁ := (measurePreserving_fst (μ := Q) (ν := Q)).comp hπ
  have hπ₂ := (measurePreserving_snd (μ := Q) (ν := Q)).comp hπ
  have hζ₁ : IsRegularWhiteNoise l ζ₁ Q₂ := hζ.comp_measurePreserving hπ₁
  have hζ₂ : IsRegularWhiteNoise l ζ₂ Q₂ := hζ.comp_measurePreserving hπ₂
  have hpair : IndepFun (fun q : Height × (W × W) => q.2.1) (fun q => q.2.2) Q₂ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.fst.aemeasurable
      measurable_snd.snd.aemeasurable).2
    exact hπ.map_eq.trans (congrArg₂ Measure.prod hπ₁.map_eq.symm hπ₂.map_eq.symm)
  have hi₁ : Indep (noiseSigma ζ₁ S) (noiseSigma ζ₂ S) Q₂ :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hpair)
        (noise_projection_le hζ.toIsWhiteNoise (fun q : Height × (W × W) => q.2.2) S))
      (noise_projection_le hζ.toIsWhiteNoise (fun q : Height × (W × W) => q.2.1) S)
  have hi₂ : Indep (MeasurableSpace.comap (Prod.fst : Height × (W × W) → Height) inferInstance)
      (noiseSigma ζ₁ S ⊔ noiseSigma ζ₂ S) Q₂ := by
    have hh : IndepFun (Prod.fst : Height × (W × W) → Height) Prod.snd Q₂ :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hh) (sup_le
      (noise_projection_le (hζ.comp_measurePreserving
        (measurePreserving_fst (μ := Q) (ν := Q))).toIsWhiteNoise Prod.snd S)
      (noise_projection_le (hζ.comp_measurePreserving
        (measurePreserving_snd (μ := Q) (ν := Q))).toIsWhiteNoise Prod.snd S))
  have hprob := hcontrast l hl8 hlt Ω P ξ hξ _ Q₂ ζ₁ ζ₂ hζ₁ hζ₂ d v hwin μ hμ
    Prod.fst measurable_fst (measurePreserving_fst (μ := μ) (ν := Q.prod Q)).map_eq
    hi₁ hi₂ s 1 hs (Or.inl rfl) hK1s
  have hsubset : {q | A < smoothedHeight 1 (flow η d v ζ₁ 0 s q.1 q) 0 -
      smoothedHeight 1 (flow η d v ζ₂ 0 s q.1 q) 0} ⊆
      {q : Height × (W × W) | 1 < X 0 (q.1, q.2.1) - X 0 (q.1, q.2.2)} := by
    intro q hq
    change 1 < X 0 (q.1, q.2.1) - X 0 (q.1, q.2.2)
    unfold X centeredMassHeight
    rw [← sub_div]
    apply (lt_div_iff₀ hAp).2
    have he : smoothedHeight 1 (flow η d v ζ₁ 0 s q.1 q) 0 =
        smoothedHeight 1 (flow η d v ζ 0 s q.1 q.2.1) 0 := rfl
    have he₂ : smoothedHeight 1 (flow η d v ζ₂ 0 s q.1 q) 0 =
        smoothedHeight 1 (flow η d v ζ 0 s q.1 q.2.2) 0 := rfl
    rw [one_mul, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← he, ← he₂]
    exact hq
  have hlow := probability_le_capped
    ((hX 0).comp (measurable_fst.prodMk measurable_snd.fst))
    ((hX 0).comp (measurable_fst.prodMk measurable_snd.snd)) hc.le
    (hprob.trans (measure_mono hsubset))
  let J (h : Height) := |smoothedHeight 1 h 0 - smoothedHeight 1 h z|
  let V (q : Height × W) := flow η d v ζ 0 s q.1 q.2
  have hV : Measurable V := (flowBasic η d v l hds hvs hdl hlt W Q ζ hζ 0 s hs0.le).1
  have hJ : Measurable J := continuous_abs.measurable.comp
    ((measurable_smooth measurable_id 1 0).sub (measurable_smooth measurable_id 1 z))
  have hJmap : (μ.prod Q).map (J ∘ V) = μ.map J :=
    stationary_increment_law hds hvs hdl hlt hζ hμ hs0 z
  obtain ⟨M, k, _, hmix⟩ := smoothedHeightMixing l hl hlt
  have hJi : Integrable J μ := (integrable_const (M * Real.exp (-k))).mono'
    hJ.aestronglyMeasurable (hμ.2.1.mono fun h hh => by
      change ‖J h‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), ← mul_one (-k)]
      exact (hmix 1 le_rfl h hh.1 0 z).1)
  have hVi : Integrable (J ∘ V) (μ.prod Q) := by
    have h := integrable_map_measure (g := (id : ℝ → ℝ)) (μ := μ.prod Q) measurable_id.aestronglyMeasurable
      (hJ.comp hV).aemeasurable
    rw [hJmap] at h
    exact h.1 ((integrable_map_measure measurable_id.aestronglyMeasurable hJ.aemeasurable).2 hJi)
  have hVJ : (∫ q, J (V q) ∂μ.prod Q) = ∫ h, J h ∂μ := by
    have h := integral_map (f := id) (μ := μ.prod Q) (hJ.comp hV).aemeasurable measurable_id.aestronglyMeasurable
    rw [hJmap] at h
    exact h.symm.trans (integral_map hJ.aemeasurable measurable_id.aestronglyMeasurable)
  have hcap : (∫ q, cappedDist (X 0 q) (X z q + shift q.1) ∂μ.prod Q) ≤
      (∫ h, J h ∂μ) / A := by
    rw [← hVJ, ← integral_div]
    refine integral_mono (integrable_cappedDist (hX 0) ((hX z).add (hshift.comp measurable_fst)))
      (hVi.div_const _) fun q => ?_
    change cappedDist (X 0 q) (X z q + shift q.1) ≤ J (V q) / A
    refine (min_le_right _ _).trans_eq ?_
    have he : X 0 q - (X z q + shift q.1) =
        (smoothedHeight 1 (V q) 0 - smoothedHeight 1 (V q) z) / A := by
      unfold X centeredMassHeight shift V
      ring
    rw [he, abs_div, abs_of_pos hAp]
  refine ⟨z, by rw [hz]; unfold R; ring, ?_⟩
  let I := ∫ q : Height × (W × W), cappedDist (X 0 (q.1, q.2.1)) (X 0 (q.1, q.2.2))
    ∂μ.prod (Q.prod Q)
  change c ≤ I at hlow
  change I ≤ 2 * (∫ q, cappedDist (X 0 q) (X z q + shift q.1) ∂μ.prod Q) + 6 * (c / 16) at hcomp
  have hlast : c / 4 ≤ (∫ h, J h ∂μ) / A := by linarith only [hlow, hcomp, hcap, hc]
  exact (le_div_iff₀ hAp).1 hlast

end KPZ.Spread

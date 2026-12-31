module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The change of variables in the fibres of a triangular map

`T (q, V) = (F q, G q V)` has a continuous positive joint inverse Jacobian `J` on a product of
compact spaces. Then every fibre map `G q` has the density `J (F q, ·)` divided by its integral.
Used for `CalRestrictedLipschitz` (P2:L4803–4807).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SigmaModel.CalRestrictedLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [SecondCountableTopology Y] [PseudoMetricSpace X] in
private theorem integrable_section [TopologicalSpace X] (ν : Measure Y) [IsFiniteMeasure ν]
    {J : X × Y → ℝ} (hJ : Continuous J) (q : X) : Integrable (fun z => J (q, z)) ν :=
  (hJ.comp (Continuous.prodMk_right q)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Fibre change of variables.** -/
theorem lintegral_fibre (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (ν : Measure Y) [IsProbabilityMeasure ν] (F : X ≃ X) (G : X → Y ≃ Y)
    (hF : Continuous F) (hFi : Measurable F.symm)
    (hG : Continuous (fun p : X × Y => G p.1 p.2))
    (J : X × Y → ℝ) (hJ : Continuous J) (hpos : ∀ r, 0 < J r)
    (hchange : ∀ φ : X × Y → ℝ≥0∞, Measurable φ →
      ∫⁻ w, φ w ∂μ.prod ν =
        ∫⁻ r, ENNReal.ofReal (J r) * φ (F.symm r.1, (G (F.symm r.1)).symm r.2) ∂μ.prod ν)
    (q : X) (H : Y → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ V, H (G q V) ∂ν =
      ∫⁻ z, ENNReal.ofReal (J (F q, z) / ∫ w, J (F q, w) ∂ν) * H z ∂ν := by
  set Z : X → ℝ := fun q' => ∫ w, J (q', w) ∂ν with hZ
  have hZpos : ∀ q', 0 < Z q' := by
    intro q'
    have hsupp : Function.support (fun z => J (q', z)) = univ :=
      Set.eq_univ_of_forall fun z => (hpos _).ne'
    rw [hZ]
    refine (integral_pos_iff_support_of_nonneg (fun z => (hpos _).le)
      (integrable_section ν hJ q')).mpr ?_
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hZc : Continuous Z := by
    have h := continuous_parametric_integral_of_continuous (μ := ν)
      (f := fun (q' : X) (w : Y) => J (q', w)) (by exact hJ) isCompact_univ
    simpa only [setIntegral_univ] using h
  have hDc : Continuous (fun p : X × Y => J (F p.1, p.2) / Z (F p.1)) := by
    have h1 : Continuous (fun p : X × Y => J (F p.1, p.2)) :=
      hJ.comp ((hF.comp continuous_fst).prodMk continuous_snd)
    exact h1.div (hZc.comp (hF.comp continuous_fst)) fun p => (hZpos _).ne'
  -- the identity in the mean over `q`, for every test
  have hmean : ∀ H : Y → ℝ≥0∞, Measurable H → ∀ φ : X → ℝ≥0∞, Measurable φ →
      ∫⁻ a, φ a * ∫⁻ V, H (G a V) ∂ν ∂μ =
        ∫⁻ a, φ a * ∫⁻ z, ENNReal.ofReal (J (F a, z) / Z (F a)) * H z ∂ν ∂μ := by
    intro H hH φ hφ
    have h1 : ∀ φ : X → ℝ≥0∞, Measurable φ → ∀ H : Y → ℝ≥0∞, Measurable H →
        ∫⁻ a, φ a * ∫⁻ V, H (G a V) ∂ν ∂μ =
          ∫⁻ b, φ (F.symm b) * ∫⁻ z, ENNReal.ofReal (J (b, z)) * H z ∂ν ∂μ := by
      intro φ hφ H hH
      have hm : Measurable (fun w : X × Y => φ w.1 * H (G w.1 w.2)) :=
        (hφ.comp measurable_fst).mul (hH.comp hG.measurable)
      have hm' : Measurable (fun r : X × Y => ENNReal.ofReal (J r) * (φ (F.symm r.1) * H r.2)) :=
        hJ.measurable.ennreal_ofReal.mul
          ((hφ.comp (hFi.comp measurable_fst)).mul (hH.comp measurable_snd))
      have hl : ∫⁻ a, φ a * ∫⁻ V, H (G a V) ∂ν ∂μ =
          ∫⁻ w, φ w.1 * H (G w.1 w.2) ∂μ.prod ν := by
        rw [lintegral_prod _ hm.aemeasurable]
        refine lintegral_congr fun a => (lintegral_const_mul _ ?_).symm
        exact hH.comp (hG.measurable.comp measurable_prodMk_left)
      rw [hl, hchange _ hm]
      have hr : (fun r : X × Y => ENNReal.ofReal (J r) *
            (φ (F.symm r.1) * H (G (F.symm r.1) ((G (F.symm r.1)).symm r.2)))) =
          fun r => ENNReal.ofReal (J r) * (φ (F.symm r.1) * H r.2) := by
        funext r
        rw [Equiv.apply_symm_apply]
      rw [hr, lintegral_prod _ hm'.aemeasurable]
      refine lintegral_congr fun b => ?_
      have hmz : Measurable (fun z => ENNReal.ofReal (J (b, z)) * H z) :=
        ((hJ.comp (Continuous.prodMk_right b)).measurable.ennreal_ofReal).mul hH
      rw [← lintegral_const_mul _ hmz]
      exact lintegral_congr fun z => by ring
    have h2 : ∀ φ : X → ℝ≥0∞, Measurable φ →
        ∫⁻ a, φ a ∂μ = ∫⁻ b, φ (F.symm b) * ENNReal.ofReal (Z b) ∂μ := by
      intro φ hφ
      have h := h1 φ hφ (fun _ => 1) measurable_const
      simp only [lintegral_const, measure_univ, mul_one] at h
      rw [h]
      refine lintegral_congr fun b => ?_
      rw [hZ, ofReal_integral_eq_lintegral_ofReal (integrable_section ν hJ b)
        (Filter.Eventually.of_forall fun z => (hpos _).le)]
    set B : X → ℝ≥0∞ := fun a => ∫⁻ z, ENNReal.ofReal (J (F a, z) / Z (F a)) * H z ∂ν with hB
    have hBm : Measurable B := by
      refine Measurable.lintegral_prod_right' (f := fun p : X × Y =>
        ENNReal.ofReal (J (F p.1, p.2) / Z (F p.1)) * H p.2) ?_
      exact hDc.measurable.ennreal_ofReal.mul (hH.comp measurable_snd)
    have h3 : ∫⁻ a, φ a * B a ∂μ =
        ∫⁻ b, φ (F.symm b) * ∫⁻ z, ENNReal.ofReal (J (b, z)) * H z ∂ν ∂μ := by
      have h := h2 (fun a => φ a * B a) (hφ.mul hBm)
      refine h.trans (lintegral_congr fun b => ?_)
      rw [mul_assoc]
      congr 1
      have hmz : Measurable (fun z => ENNReal.ofReal (J (b, z) / Z b) * H z) :=
        (((hJ.comp (Continuous.prodMk_right b)).div_const _).measurable.ennreal_ofReal).mul hH
      rw [hB]
      simp only [Equiv.apply_symm_apply]
      rw [← lintegral_mul_const _ hmz]
      refine lintegral_congr fun z => ?_
      rw [mul_right_comm, ← ENNReal.ofReal_mul (div_nonneg (hpos _).le (hZpos _).le),
        div_mul_cancel₀ _ (hZpos b).ne']
    exact (h1 φ hφ H hH).trans h3.symm
  have hlaw : ν.map (G q) = ν.withDensity fun z => ENNReal.ofReal (J (F q, z) / Z (F q)) := by
    have hGc : ∀ a, Continuous (G a) := fun a => hG.comp (Continuous.prodMk_right a)
    have hDm : ∀ a, Measurable (fun z => ENNReal.ofReal (J (F a, z) / Z (F a))) := fun a =>
      (hDc.comp (Continuous.prodMk_right a)).measurable.ennreal_ofReal
    have hmass : IsFiniteMeasure
        (ν.withDensity fun z => ENNReal.ofReal (J (F q, z) / Z (F q))) :=
      isFiniteMeasure_withDensity_ofReal
        ((integrable_section ν hJ (F q)).div_const (Z (F q))).hasFiniteIntegral
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have hf : Measurable (fun y => (f y : ℝ≥0∞)) :=
      f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hf (hGc q).measurable,
      lintegral_withDensity_eq_lintegral_mul ν (hDm q) hf]
    simp only [Pi.mul_apply]
    set a : X → ℝ := fun c => ∫ V, (f (G c V) : ℝ) ∂ν with ha
    set b : X → ℝ := fun c => ∫ z, J (F c, z) / Z (F c) * (f z : ℝ) ∂ν with hb
    have hfr : Continuous (fun y => (f y : ℝ)) := NNReal.continuous_coe.comp f.continuous
    have hac : Continuous a := by
      have h := continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun (c : X) (V : Y) => (f (G c V) : ℝ)) (hfr.comp hG) isCompact_univ
      simpa only [setIntegral_univ] using h
    have hbc : Continuous b := by
      have h := continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun (c : X) (z : Y) => J (F c, z) / Z (F c) * (f z : ℝ))
        (hDc.mul (hfr.comp continuous_snd)) isCompact_univ
      simpa only [setIntegral_univ] using h
    have hai : ∀ c, ∫⁻ V, (f (G c V) : ℝ≥0∞) ∂ν = ENNReal.ofReal (a c) := by
      intro c
      have hi : Integrable (fun V => (f (G c V) : ℝ)) ν :=
        (hfr.comp (hGc c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [ha, ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => NNReal.coe_nonneg _)]
      simp only [ENNReal.ofReal_coe_nnreal]
    have hbi : ∀ c, ∫⁻ z, ENNReal.ofReal (J (F c, z) / Z (F c)) * (f z : ℝ≥0∞) ∂ν =
        ENNReal.ofReal (b c) := by
      intro c
      have hi : Integrable (fun z => J (F c, z) / Z (F c) * (f z : ℝ)) ν :=
        ((hDc.comp (Continuous.prodMk_right c)).mul hfr).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hb, ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ =>
        mul_nonneg (div_nonneg (hpos _).le (hZpos _).le) (NNReal.coe_nonneg _))]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul (div_nonneg (hpos _).le (hZpos _).le), ENNReal.ofReal_coe_nnreal]
    have hae : (fun c => ENNReal.ofReal (a c)) =ᵐ[μ] fun c => ENNReal.ofReal (b c) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hac.measurable.ennreal_ofReal
        hbc.measurable.ennreal_ofReal fun s hs _ => ?_
      have h := hmean _ hf (s.indicator 1) (measurable_one.indicator hs)
      simp only [hai, hbi] at h
      rw [← lintegral_indicator hs, ← lintegral_indicator hs]
      have hi : ∀ g : X → ℝ≥0∞,
          (fun c => s.indicator 1 c * g c) = s.indicator g := by
        intro g
        funext c
        by_cases hc : c ∈ s <;> simp [hc]
      rwa [hi, hi] at h
    have hae' : a =ᵐ[μ] b := by
      filter_upwards [hae] with c hc
      have h1 : 0 ≤ a c := integral_nonneg fun _ => NNReal.coe_nonneg _
      have h2 : 0 ≤ b c := integral_nonneg fun _ =>
        mul_nonneg (div_nonneg (hpos _).le (hZpos _).le) (NNReal.coe_nonneg _)
      exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hc
    have hab : a = b := Measure.eq_of_ae_eq hae' hac hbc
    rw [hai, hbi, hab]
  have h := congrArg (fun m : Measure Y => ∫⁻ y, H y ∂m) hlaw
  have hGm : Measurable (G q) := (hG.comp (Continuous.prodMk_right q)).measurable
  have hDm : Measurable (fun z => ENNReal.ofReal (J (F q, z) / Z (F q))) :=
    (hDc.comp (Continuous.prodMk_right q)).measurable.ennreal_ofReal
  rw [lintegral_map hH hGm, lintegral_withDensity_eq_lintegral_mul ν hDm hH] at h
  exact h

end SigmaModel.CalRestrictedLipschitz

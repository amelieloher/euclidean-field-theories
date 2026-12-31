module

public import KPZ.Statements.Sec08.Tails
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# The cost of restricting the middle crossing to a disk

The sampled-path bound controls the probability of losing half the mass
in Step 3 of the proof of Lemma 9.11. The indicator test is stated as a mass threshold,
so it is defined also where the confined mass vanishes.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- Paths that stay in the disk at all active times. -/
@[expose] public def forecastTwo_diskPaths (a b : ℝ) (x : Plane) (R : ℝ) : Set Path :=
  {X | ∀ q ∈ Icc (a + 1) (b - 1) ∩ Icc a b, X q ∈ Metric.closedBall x R}

/-- The confinement event is a closed subset of path space. -/
public theorem forecastTwo_diskPaths_measurable (a b : ℝ) (x : Plane) (R : ℝ) :
    MeasurableSet (forecastTwo_diskPaths a b x R) := by
  apply IsClosed.measurableSet
  have h : forecastTwo_diskPaths a b x R =
      ⋂ q ∈ Icc (a + 1) (b - 1) ∩ Icc a b, (fun X : Path => X q) ⁻¹' Metric.closedBall x R := by
    ext X
    simp only [forecastTwo_diskPaths, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [h]
  exact isClosed_biInter fun q _ => Metric.isClosed_closedBall.preimage (continuous_eval_const q)

/-- Weighted mass of confined bridges with both ends at the centre. -/
@[expose] public noncomputable def forecastTwo_diskMass
    {Ω : Type} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (a b : ℝ) (x : Plane) (R : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ X in forecastTwo_diskPaths a b x R,
    ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω) ∂bridge a b x x

/-- Except on an event bounded by twice the sampled path's exit probability,
the confined mass retains at least half the total bridge mass. -/
public theorem forecastTwo_disk_half {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hab : a + 2 ≤ b)
    (x : Plane) (R : ℝ) :
    let U := forecastTwo_diskPaths a b x R
    let μ := sampledLaw η d v P ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac (x, x)))
    P {ω | forecastTwo_diskMass η d v ξ a b x R ω <
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b x x ω))} ≤
      2 * μ (Prod.snd ⁻¹' Uᶜ) := by
  intro U μ
  have hU : MeasurableSet U := forecastTwo_diskPaths_measurable a b x R
  obtain ⟨K, hK, hμ, hKae⟩ :=
    SampledPath.sampledPath_fiber (η := η) (x := x) (y := x) hd hv le_top hξ hab
  have hφ : Measurable (fun ω => K ω Uᶜ) := K.measurable_coe hU.compl
  let G := {ω | (2 : ℝ≥0∞)⁻¹ ≤ K ω Uᶜ}
  have hG : MeasurableSet G := measurableSet_le measurable_const hφ
  have hsub : {ω | forecastTwo_diskMass η d v ξ a b x R ω <
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b x x ω))}
      ≤ᵐ[P] G := by
    filter_upwards [hKae] with ω hω hw
    let z := Real.exp (twoEndedHeight η d v ξ a b x x ω)
    have hz : 0 < z := Real.exp_pos _
    let I := Icc (a + 1) (b - 1) ∩ Icc a b
    let W (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
    have hI : MeasurableSet I := measurableSet_Icc.inter measurableSet_Icc
    have hIb : Bornology.IsBounded I := (Metric.isBounded_Icc (a + 1) (b - 1)).subset
      inter_subset_left
    have hm : Measurable (fun p : Path × Ω => weight η d v ξ I p.1 p.2) :=
      Foundations.Measurability.measurable_weight (ξ := ξ) η hd hv (by simp)
        hξ.measurable_uncurry hI hIb
    have hmap : Measurable (fun X : Path => (X, ω)) := measurable_id.prodMk measurable_const
    have hw' := hm.comp hmap
    change Measurable (fun X : Path => weight η d v ξ I X ω) at hw'
    have hW : Measurable W := by
      unfold W
      exact ENNReal.measurable_ofReal.comp hw'
    have hKU : K ω U = (ENNReal.ofReal z)⁻¹ * forecastTwo_diskMass η d v ξ a b x R ω := by
      rw [hω, Real.exp_neg, ENNReal.ofReal_inv_of_pos hz,
        withDensity_apply _ hU, lintegral_const_mul _ hW]
      rfl
    have hle : K ω U ≤ (2 : ℝ≥0∞)⁻¹ := by
      rw [hKU]
      calc
        _ ≤ (ENNReal.ofReal z)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal z) :=
          by gcongr
        _ = _ := by
          rw [← mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hz).ne'
            ENNReal.ofReal_ne_top, mul_one]
    show (2 : ℝ≥0∞)⁻¹ ≤ K ω Uᶜ
    rw [measure_compl hU (measure_ne_top (K ω) U), measure_univ]
    calc
      (2 : ℝ≥0∞)⁻¹ = 1 - (2 : ℝ≥0∞)⁻¹ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by finiteness)).mp
        rw [ENNReal.toReal_sub_of_le (by norm_num) (by norm_num)]
        norm_num
      _ ≤ _ := tsub_le_tsub_left hle _
  have hmark : (2 : ℝ≥0∞)⁻¹ * P G ≤ ∫⁻ ω, K ω Uᶜ ∂P := by
    calc
      _ = ∫⁻ ω, G.indicator (fun _ => (2 : ℝ≥0∞)⁻¹) ω ∂P := by
        rw [lintegral_indicator hG, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := lintegral_mono fun ω => by
        by_cases hw : ω ∈ G
        · rw [indicator_of_mem hw]
          exact hw
        · rw [indicator_of_notMem hw]
          exact bot_le
  have hprod : μ (Prod.snd ⁻¹' Uᶜ) = ∫⁻ ω, K ω Uᶜ ∂P := by
    unfold μ
    rw [hμ, Measure.compProd_apply (measurable_snd hU.compl)]
    rfl
  calc
    _ ≤ P G := measure_mono_ae hsub
    _ = 2 * ((2 : ℝ≥0∞)⁻¹ * P G) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ _ := by rw [hprod]; gcongr

/-- A high unrestricted crossing remains high after confinement except for the
loss bounded by the sampled exit probability. -/
public theorem forecastTwo_disk_high (hpaths : SampledPathTails.Stmt) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {η : Mollifier} {d v a b : ℝ}, 0 < d → 0 < v → a + 2 ≤ b →
    ∀ (x : Plane) {R r h L : ℝ}, 0 ≤ R → Real.log 2 ≤ h →
      (b - a) * twoEndedGrowthSize η d v P ξ (b - a) ≤ 4 * r ^ 2 → 0 ≤ r →
      -h ≤ Real.log (heatKernel (b - a) 0) →
      P {ω | L + 2 * h ≤ twoEndedHeight η d v ξ a b x x ω} ≤
        P {ω | ENNReal.ofReal (Real.exp (L - Real.log (heatKernel (b - a) 0))) ≤
          forecastTwo_diskMass η d v ξ a b x (R * r) ω} +
          ENNReal.ofReal (C * Real.exp (-(c * R ^ 2))) := by
  obtain ⟨C, c, hC, hc, hpaths⟩ := hpaths
  refine ⟨2 * C, c / 4, by positivity, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ η d v a b hd hv hab x R r h L hR hh hr hr0 hfree
  let U := forecastTwo_diskPaths a b x (R * r)
  let μ := sampledLaw η d v P ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac (x, x)))
  let E := {ω | ENNReal.ofReal (Real.exp (L - Real.log (heatKernel (b - a) 0))) ≤
    forecastTwo_diskMass η d v ξ a b x (R * r) ω}
  let B := {ω | forecastTwo_diskMass η d v ξ a b x (R * r) ω <
    (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b x x ω))}
  have hsub : {ω | L + 2 * h ≤ twoEndedHeight η d v ξ a b x x ω} ⊆ E ∪ B := by
    intro ω hw
    by_cases hbad : ω ∈ B
    · exact Or.inr hbad
    · apply Or.inl
      have hgood : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b x x ω)) ≤
          forecastTwo_diskMass η d v ξ a b x (R * r) ω := le_of_not_gt hbad
      have hh' : L + 2 * h ≤ twoEndedHeight η d v ξ a b x x ω := hw
      have hcmp : ENNReal.ofReal (Real.exp (L - Real.log (heatKernel (b - a) 0))) ≤
          (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b x x ω)) := by
        have hex (w : ℝ) : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp w) =
            ENNReal.ofReal (Real.exp (-Real.log 2 + w)) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        rw [hex]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        linarith only [hfree, hh, hh']
      exact hcmp.trans hgood
  have hroot : Real.sqrt ((b - a) * twoEndedGrowthSize η d v P ξ (b - a)) ≤ 2 * r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by linarith only [hr, show (2 * r) ^ 2 = 4 * r ^ 2 by ring]⟩
  have hbound : μ (Prod.snd ⁻¹' Uᶜ) ≤ ENNReal.ofReal (C * Real.exp (-c * (R / 2) ^ 2)) := by
    have H := (hpaths η d v ⊤ hd hv le_top Ω P ξ hξ a b hab x x).2 (R / 2) (by linarith)
    apply le_trans (measure_mono ?_) H
    intro p hp
    have hhbad : ¬ ∀ q ∈ Icc (a + 1) (b - 1) ∩ Icc a b, p.2 q ∈ Metric.closedBall x (R * r) := hp
    push Not at hhbad
    obtain ⟨q, hq, hq'⟩ := hhbad
    refine ⟨q, hq.2, ?_⟩
    rw [sub_self x, smul_zero, sub_zero]
    have hdist : R * r < ‖p.2 q - x‖ := by
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hq'
    exact (show (R / 2) * Real.sqrt ((b - a) * twoEndedGrowthSize η d v P ξ (b - a)) ≤ R * r by
      calc
        _ ≤ (R / 2) * (2 * r) := mul_le_mul_of_nonneg_left hroot (by linarith)
        _ = _ := by ring).trans_lt hdist
  have hhB : P B ≤ ENNReal.ofReal (2 * C * Real.exp (-(c / 4 * R ^ 2))) := by
    calc
      _ ≤ 2 * μ (Prod.snd ⁻¹' Uᶜ) :=
        forecastTwo_disk_half hξ.toIsWhiteNoise hd hv.le hab x (R * r)
      _ ≤ 2 * ENNReal.ofReal (C * Real.exp (-c * (R / 2) ^ 2)) := by gcongr
      _ = _ := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [mul_assoc]
        congr 2
        ring_nf
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right hhB _))

end KPZ

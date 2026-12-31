module

public import KPZ.Proofs.Sec09b.Partition.FreePartition
public import KPZ.Statements.Window
import KPZ.Proofs.Sec09b.Partition.WeightedTail
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Closed.RoughBounds
import KPZ.Proofs.Sec09a.PrescribedEnds.Sampling

/-!
# Short-scale bound for the sampled path

The cancellation of the sampling normalization in Step 3 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

private theorem lintegral_restore_mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v t : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (ht : 2 ≤ t)
    {G : Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 t 0 0 p.1)) * G p.2
        ∂heightSampledLaw η d v P ξ t) =
      ∫⁻ X, G X ∂bridge 0 t 0 0 := by
  let I := Icc 1 (t - 1)
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  let μ := heightSampledLaw η d v P ξ t
  have ht₀ : 0 < t := by linarith
  have hM : ∀ᵐ ω ∂P, pathMass η d v ξ I 0 t ν 1 ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 t 0 0 ω)) := by
    filter_upwards [(Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
      0 t (by rwa [zero_add])).1] with ω hω
    rw [← mass_eq_pathMass]
    simpa only [twoEndedMass, zero_add] using hω 0 0
  have hMt : ∀ᵐ ω ∂P, pathMass η d v ξ I 0 t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I 0 t ν 1 ω ≠ ⊤ := by
    filter_upwards [hM] with ω hω
    rw [hω]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have H := pathSampledLawIntegral η d v ⊤ hd hv le_top Ω P ξ hξ 0 t ht₀ I measurableSet_Icc
    ν inferInstance 1 measurable_const hMt (fun p => G p.2) (hG.comp measurable_snd)
  have he : μ = pathSampledLaw η d v P ξ I 0 t ν 1 := sampledLaw_eq_pathSampledLaw _ _ _ _ _ _
  rw [← he] at H
  have hbridge (ω : Ω) : (bridgeKernel 0 t ∘ₖ ν) ω = bridge 0 t 0 0 := by
    dsimp only [ν]
    rw [Kernel.comp_apply, Kernel.const_apply, Measure.dirac_bind (bridgeKernel 0 t).measurable,
      Foundations.Measurability.bridgeKernel_apply]
  obtain ⟨_, hfst⟩ := PrescribedEnds.probability_sampled_fst (η := η) hd hv ht hξ
  calc
    _ = ∫⁻ p, pathMass η d v ξ I 0 t ν 1 p.1 * G p.2 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hfst.quasiMeasurePreserving.ae hM] with p hp
      rw [hp]
    _ = ∫⁻ ω, pathMass η d v ξ I 0 t ν G ω ∂P := by
      rw [H]
      apply lintegral_congr
      intro ω
      rw [hbridge, pathMass, show ν ω = Measure.dirac (0, 0) by dsimp only [ν]; rw [Kernel.const_apply],
        lintegral_dirac]
      simp only [Pi.one_apply, one_mul]
    _ = _ := by
      have h := pathMassMean η d v ⊤ hd hv le_top Ω P ξ hξ 0 t ht₀ I measurableSet_Icc
        (Metric.isBounded_Icc _ _) (Measure.dirac (0, 0)) inferInstance G hG
      rw [lintegral_dirac] at h
      exact h

/-- Uniform short-scale base case for the dyadic iteration. -/
public theorem sampled_short_partition (η : Mollifier) {Cw : ℝ} (hCw : 1 ≤ Cw) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v → ∀ {s : ℝ}, 4 ≤ s → s ≤ 8 → ∀ {n : ℕ}, 1 ≤ n →
      let μ := heightSampledLaw η d v P ξ (n * s)
      Integrable (fun p => partitionMaxima s n p.2) μ ∧
        (∫ p, partitionMaxima s n p.2 ∂μ) ≤ B * n * s := by
  obtain ⟨a, K, ha, hK, hfree⟩ := free_partition_exp_moment
  obtain ⟨D, _, hD, _, hrough⟩ := roughBounds η Cw hCw
  refine ⟨(K + D) / a, div_pos (add_pos hK hD) ha, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs hs₁ n hn
  dsimp only
  let t : ℝ := n * s
  let μ := heightSampledLaw η d v P ξ t
  let H := twoEndedHeight η d v ξ 0 t 0 0
  let F (p : Ω × Path) := H p.1
  let U (p : Ω × Path) := partitionMaxima s n p.2
  let f (p : Ω × Path) := a * U p + F p
  have ht : 2 ≤ t := by
    have H : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [t]
    nlinarith
  obtain ⟨hμ, hfst⟩ := PrescribedEnds.probability_sampled_fst (η := η) hw.d_pos hw.v_pos.le ht hξ
  have hHi : Integrable H P := memLp_one_iff_integrable.mp (Foundations.twoEndedIntegrable η d v ⊤
    hw.d_pos hw.v_pos.le le_top Ω P ξ hξ.toIsWhiteNoise 0 t (by rwa [zero_add]) 0 0 1 ENNReal.one_ne_top)
  have hFi : Integrable F μ := hfst.integrable_comp_of_integrable (g := H) hHi
  have hFm : Measurable F :=
    ((Foundations.twoEndedConvex η d v ⊤ hw.d_pos hw.v_pos.le le_top Ω P ξ hξ.toIsWhiteNoise
      0 t (by rwa [zero_add])).2.1 0 0).comp hfst.measurable
  have hFe : (∫ p, F p ∂μ) = ∫ ω, H ω ∂P := by
    have hm : μ.map (Prod.fst : Ω × Path → Ω) = P := hfst.map_eq
    have ha : AEStronglyMeasurable H (μ.map Prod.fst) := hm.symm ▸ hHi.aestronglyMeasurable
    change (∫ p, H p.1 ∂μ) = _
    rw [← integral_map hfst.measurable.aemeasurable ha, hm]
  have hUm : Measurable U := (continuous_partitionMaxima s n).measurable.comp measurable_snd
  have hfm : Measurable f := (hUm.const_mul a).add hFm
  have hG : Measurable (fun X => ENNReal.ofReal (Real.exp (a * partitionMaxima s n X))) :=
    ((continuous_partitionMaxima s n).measurable.const_mul a).exp.ennreal_ofReal
  have he : (∫⁻ p, ENNReal.ofReal (Real.exp (f p)) ∂μ) ≤ ENNReal.ofReal (Real.exp (K * n * s)) := by
    simp only [f, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [mul_comm (ENNReal.ofReal (Real.exp (a * U _)))]
    rw [lintegral_restore_mass hξ hw.d_pos hw.v_pos.le ht hG]
    exact hfree s hs hs₁ n hn
  have hei : Integrable (fun p => Real.exp (f p)) μ := by
    refine ⟨hfm.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using he.trans_lt ENNReal.ofReal_lt_top
  have hUi : Integrable U μ := by
    refine ((hei.add hFi.norm).div_const a).mono' hUm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (partitionMaxima_nonneg s n p.2), le_div_iff₀ ha]
      have hp := Real.add_one_le_exp (f p)
      change U p * a ≤ Real.exp (f p) + ‖F p‖
      rw [Real.norm_eq_abs]
      dsimp only [f] at hp
      linarith only [hp, neg_abs_le (F p)]
  refine ⟨hUi, ?_⟩
  have h := exp_integral_le_of_lintegral ((hUi.const_mul a).add hFi) hfm he
  change (∫ p, a * U p + F p ∂μ) ≤ _ at h
  have hia : Integrable (fun p => a * U p) μ := hUi.const_mul a
  rw [integral_add hia hFi, integral_const_mul, hFe] at h
  have hl := (hrough d v hw.toWindow ⊤ le_top le_top Ω P ξ hξ 0 t (by rwa [zero_add]) 0 0).1
  change (∫ p, U p ∂μ) ≤ _
  rw [← mul_le_mul_iff_right₀ ha]
  rw [show a * ((K + D) / a * n * s) = (K + D) * n * s by field_simp]
  simp only [sub_zero] at hl
  change -D * t ≤ ∫ p, H p ∂P at hl
  dsimp only [t] at hl
  nlinarith only [h, hl]

end KPZ.Partition

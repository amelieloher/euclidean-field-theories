module

public import KPZ.Statements.Foundations.Noise
import KPZ.Proofs.Foundations.Noise.Isonormal
import KPZ.Proofs.Foundations.Noise.Limit
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Existence of white noise

The isonormal embedding is realized jointly measurably by choosing representatives
on a countable dense set and taking limits of geometrically accurate approximations.
-/

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace KPZ.Foundations

private theorem jointlyMeasurable_isometry {H Ω : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SeparableSpace H] [MeasurableSpace Ω] {P : Measure Ω}
    (U : H →ₗᵢ[ℝ] Lp ℝ 2 P) :
    ∃ ξ : H → Ω → ℝ, Measurable (Function.uncurry ξ) ∧ ∀ h, ξ h =ᵐ[P] U h := by
  classical
  let d := denseSeq H
  let r (n : ℕ) : ℝ≥0 := (1 / 2) ^ n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hex (n : ℕ) (h : H) : ∃ k, dist h (d k) < (r n : ℝ) :=
    Metric.denseRange_iff.mp (denseRange_denseSeq H) h _ (by exact_mod_cast hr n)
  let a (n : ℕ) (h : H) := d (Nat.find (hex n h))
  have ha (n : ℕ) (h : H) : dist (a n h) h < (r n : ℝ) := by
    rw [dist_comm]
    exact Nat.find_spec (hex n h)
  let ξ (h : H) (ω : Ω) := Noise.sequenceLimit (fun n => U (a n h) ω)
  refine ⟨ξ, Noise.measurable_sequenceLimit (fun n => ?_), fun h => ?_⟩
  · exact Measurable.find
      (f := fun k (p : H × Ω) => U (d k) p.2)
      (p := fun k (p : H × Ω) => dist p.1 (d k) < (r n : ℝ))
      (fun k => (Lp.stronglyMeasurable (U (d k))).measurable.comp measurable_snd)
      (fun k => measurableSet_lt (measurable_fst.dist measurable_const) measurable_const)
      (fun p => hex n p.1)
  · let f (n : ℕ) := U (a n h)
    have hdist (n : ℕ) : dist (f n) (U h) < (r n : ℝ) := by
      rw [U.isometry.dist_eq]
      exact ha n h
    have hrmono : Antitone r := by
      exact pow_right_anti₀ (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    have hsum : (∑' n, (2 : ℝ≥0∞) * (r n : ℝ≥0∞)) ≠ ∞ := by
      rw [ENNReal.tsum_mul_left]
      apply ENNReal.mul_ne_top (by norm_num)
      rw [ENNReal.tsum_coe_ne_top_iff_summable]
      exact NNReal.summable_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have hac : ∀ᵐ ω ∂P, ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c) := by
      apply Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (Lp.memLp (f n)).aestronglyMeasurable)
        one_le_two hsum
      intro N n m hn hm
      rw [← Lp.edist_def]
      have hlt : dist (f n) (f m) < (2 * r N : ℝ≥0) := by
        push_cast
        have hn' := (hdist n).trans_le (NNReal.coe_le_coe.mpr (hrmono hn))
        have hm' := (hdist m).trans_le (NNReal.coe_le_coe.mpr (hrmono hm))
        rw [dist_comm (f m)] at hm'
        linarith [dist_triangle (f n) (U h) (f m)]
      exact_mod_cast hlt
    have hlim : Tendsto f atTop (𝓝 (U h)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    filter_upwards [hac, hsub] with ω hω hω'
    obtain ⟨c, hc⟩ := hω
    exact (Noise.sequenceLimit_eq hc).trans
      (tendsto_nhds_unique (hc.comp hns.tendsto_atTop) hω')

public theorem whiteNoiseExists : WhiteNoiseExists.Stmt := by
  intro l _
  let : SigmaFinite (spaceTimeMeasure l) := by
    unfold spaceTimeMeasure
    infer_instance
  have : MeasurableSpace.CountablyGenerated (ℝ × Plane) :=
    BorelSpace.countablyGenerated
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SeparableSpace (NoiseSpace l) := by
    change SeparableSpace (Lp ℝ 2 (spaceTimeMeasure l))
    let : SecondCountableTopology (Lp ℝ 2 (spaceTimeMeasure l)) := Lp.SecondCountableTopology
    exact SecondCountableTopology.to_separableSpace
  obtain ⟨Ω, mΩ, P, U, hP, hG, hmean, hcov⟩ := Noise.exists_isonormal (NoiseSpace l)
  let : MeasurableSpace Ω := mΩ
  obtain ⟨ξ, hm, he⟩ := jointlyMeasurable_isometry U
  refine ⟨Ω, mΩ, P, ξ, hP, hm, hG.congr (fun h => (he h).symm), ?_, ?_⟩
  · intro h
    exact (integral_congr_ae (he h)).trans (hmean h)
  · intro h k
    exact (integral_congr_ae ((he h).mul (he k))).trans (hcov h k)

end KPZ.Foundations

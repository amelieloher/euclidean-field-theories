module

public import KPZ.Proofs.Foundations.Flow.Existence.Tests
public import KPZ.Statements.Foundations.Equation
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Noise.WhiteNoiseL2
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Periodization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.HeineCantor
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Noise tested against approximations of a point mass

The spatial approximate identity converges at the level of Hilbert-space
noise profiles. The white-noise isometry then gives a subsequence
converging almost surely to the increment at the test point.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations.FlowExistence

private theorem cell_time_finite {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (r t : ℝ) :
    spaceTimeMeasure l (Icc r t ×ˢ univ) ≠ ⊤ := by
  rw [spaceTimeMeasure, Measure.restrict_apply (measurableSet_Icc.prod MeasurableSet.univ),
    prod_inter_prod, inter_univ, univ_inter, Measure.volume_eq_prod, Measure.prod_prod]
  exact (ENNReal.mul_lt_top (isCompact_Icc.measure_lt_top)
    ((measure_mono (KPZ.cell_subset_ball hl hlt)).trans_lt
      ((isCompact_closedBall (0 : Plane) l.toReal).measure_lt_top))).ne

private theorem profile_tendsto {η : Mollifier} {d v r t : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) {b : ℕ → ContDiffBump x}
    (hb : ∀ n, Metric.closedBall x (b n).rOut ⊆ cell l)
    (hsmall : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) {g : ℕ → NoiseSpace l}
    (hg : ∀ n, g n =ᵐ[spaceTimeMeasure l] (fun p =>
      (Icc r t).indicator 1 p.1 * Real.sqrt v *
        ∫ y in cell l, periodize l ((b n).normed volume) y * periodize l (rescale d η) (y - p.2))) :
    Tendsto g atTop (𝓝 (pathProfile η d v l (Icc r t) (ContinuousMap.const ℝ x))) := by
  let G := pathProfile η d v l (Icc r t) (ContinuousMap.const ℝ x)
  let k := periodize l (rescale d η)
  have hc : Continuous k := Profile.continuous_periodized_rescale η hl hd
  let K := Metric.closedBall (0 : Plane) (2 * l.toReal)
  have hu := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Plane) (2 * l.toReal)).uniformContinuousOn_of_continuous hc.continuousOn)
  let B : NoiseSpace l := indicatorConstLp 2 (measurableSet_Icc.prod MeasurableSet.univ)
    (cell_time_finite hl hlt r t) (Real.sqrt v)
  have hB := indicatorConstLp_coeFn (μ := spaceTimeMeasure l) (p := 2)
    (hs := measurableSet_Icc.prod MeasurableSet.univ) (hμs := cell_time_finite hl hlt r t)
    (c := Real.sqrt v)
  have hball {y z : Plane} (hy : y ∈ cell l) (hz : z ∈ cell l) : y - z ∈ K := by
    have H p (hp : p ∈ cell l) : ‖p‖ ≤ l.toReal := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using KPZ.cell_subset_ball hl hlt hp
    change dist (y - z) 0 ≤ _
    rw [dist_zero_right, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (H _ hy) (H _ hz))
  have hcell : ∀ᵐ p ∂spaceTimeMeasure l, p.2 ∈ cell l := by
    exact ae_restrict_mem (MeasurableSet.univ.prod (KPZ.Maps.measurableSet_cell l)) |>.mono fun p
      h => h.2
  have hclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ‖g n - G‖ ≤ ε * ‖B‖ := by
    obtain ⟨δ, hδ, hK⟩ := hu ε hε
    filter_upwards [hsmall.eventually_lt_const hδ] with n hn
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hG := Profile.ae_profile_eq η hd hv hl (I := Icc r t) measurableSet_Icc (isCompact_Icc.measure_lt_top)
      (ContinuousMap.const ℝ x)
    have hφ := (local_periodized_bump hl hlt (b n) (hb n)).2.2
    filter_upwards [hB, Lp.coeFn_sub (g n) G, hg n, hG, hcell] with p hBp hsub hgp hGp hp
    rw [hsub, Pi.sub_apply, hBp, hgp, hGp]
    by_cases hr : p.1 ∈ Icc r t
    · have he : ∫ y in cell l, periodize l ((b n).normed volume) y * k (y - p.2) =
          ∫ y in cell l, (b n).normed volume y * k (y - p.2) :=
        setIntegral_congr_fun (KPZ.Maps.measurableSet_cell l) fun y hy => by rw [hφ hy]
      rw [indicator_of_mem (show p ∈ Icc r t ×ˢ (univ : Set Plane) from ⟨hr, mem_univ _⟩)]
      simp only [pathProfileFun, hr, indicator_of_mem, Pi.one_apply, one_mul, mul_one,
        ContinuousMap.const_apply]
      change ‖Real.sqrt v * (∫ y in cell l, periodize l ((b n).normed volume) y * k (y - p.2)) -
        Real.sqrt v * k (x - p.2)‖ ≤ ε * ‖Real.sqrt v‖
      rw [he, ← mul_sub, norm_mul, mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine bump_average_sub_le (b n) (hb n) (hc.comp (continuous_id.sub continuous_const)) ?_
      intro y hy
      have hdist : dist (y - p.2) (x - p.2) < δ := by
        rw [dist_sub_right]
        exact (Metric.mem_ball.mp hy).trans hn
      have hh := (hK (y - p.2) (hball (hb n (Metric.ball_subset_closedBall hy)) hp)
        (x - p.2) (hball hx hp) hdist).le
      rwa [dist_eq_norm] at hh
    · simp [pathProfileFun, hr]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let a := ε / (2 * (1 + ‖B‖))
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [hclose a ha] with n hn
  rw [dist_eq_norm]
  refine hn.trans_lt ?_
  have h₁ : a * ‖B‖ ≤ a * (1 + ‖B‖) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha.le
  have h₂ : a * (1 + ‖B‖) = ε / 2 := by dsimp [a]; field_simp
  exact h₁.trans_lt (h₂.symm ▸ (show ε / 2 < ε by linarith))

public theorem ae_noise_bump_subseq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {η : Mollifier} {d v r t : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    {x : Plane} (hx : x ∈ cell l) {b : ℕ → ContDiffBump x}
    (hb : ∀ n, Metric.closedBall x (b n).rOut ⊆ cell l)
    (hsmall : Tendsto (fun n => (b n).rOut) atTop (𝓝 0)) {g : ℕ → NoiseSpace l}
    (hg : ∀ n, g n =ᵐ[spaceTimeMeasure l] (fun p =>
      (Icc r t).indicator 1 p.1 * Real.sqrt v *
        ∫ y in cell l, periodize l ((b n).normed volume) y * periodize l (rescale d η) (y - p.2))) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => ξ (g (ns n)) ω) atTop (𝓝 (noiseField η d v ξ r t x ω)) := by
  let G := pathProfile η d v l (Icc r t) (ContinuousMap.const ℝ x)
  let N := Noise.whiteNoiseToL2 hξ
  have ht : Tendsto (fun n => N (g n)) atTop (𝓝 (N G)) :=
    (N.continuous.tendsto G).comp (profile_tendsto hd hv hl hlt hx hb hsmall hg)
  obtain ⟨ns, hs, hns⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨ns, hs, ?_⟩
  have hE (n : ℕ) := Noise.whiteNoiseToL2_ae_eval hξ (g (ns n))
  filter_upwards [hns, ae_all_iff.2 hE, Noise.whiteNoiseToL2_ae_eval hξ G] with ω hw he hG
  change Tendsto (fun n => ξ (g (ns n)) ω) atTop (𝓝 (ξ G ω))
  rw [← hG]
  exact hw.congr (fun n => he n)

end KPZ.Foundations.FlowExistence

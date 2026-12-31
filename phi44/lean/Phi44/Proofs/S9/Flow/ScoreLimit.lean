module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Phi44.Proofs.S9.Flow.MovingAverages
import Phi44.Proofs.S9.Flow.ScoreCompactness
import Phi44.Proofs.S9.Flow.ScoreUniqueness
import Phi44.Proofs.S9.Flow.WeightedField
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From integration-by-parts limits to convergence of the scores

The identity at paper line 2944 can be tested on finite-coordinate
Fourier functions. Once these pairings converge and the limiting law
has full support, the entire score sequence converges on compact sets.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

private theorem score_sq_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {F G : E → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (h0 : F 0 = 0) (hG : Continuous G) (hG1 : ∀ x, |G x| ≤ 1)
    (hi : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    Integrable (fun x => (F x * G x) ^ 2) μ ∧
      (∫ x, (F x * G x) ^ 2 ∂μ) ≤ (K : ℝ) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂μ := by
  have hh (x : E) : (F x * G x) ^ 2 ≤ (K : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    have hFx := hF.dist_le_mul x 0
    rw [h0, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at hFx
    rw [← mul_pow, ← sq_abs (F x * G x), abs_mul]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      ((mul_le_mul_of_nonneg_left (hG1 x) (abs_nonneg _)).trans (by rwa [mul_one])) 2
  have hM : Integrable (fun x => (F x * G x) ^ 2) μ :=
    (hi.const_mul _).mono' ((hF.continuous.mul hG).pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hh x))
  exact ⟨hM, (integral_mono hM (hi.const_mul _) hh).trans_eq (integral_const_mul _ _)⟩

private theorem score_pair_tendsto {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 ν)) {F : ℕ → E → ℝ} {f : E → ℝ} {K : ℝ≥0}
    (hF : ∀ n, LipschitzWith K (F n)) (h0 : ∀ n, F n 0 = 0)
    (hf : LipschitzWith K f) (hf0 : f 0 = 0)
    (ht : ∀ s : Set E, IsCompact s → TendstoUniformlyOn F f atTop s)
    (hi : ∀ n, Integrable (fun x : E => ‖x‖ ^ 2) (μ n)) (hνi : Integrable (fun x : E => ‖x‖ ^ 2) ν)
    {B : ℝ} (hB : ∀ n, (∫ x, ‖x‖ ^ 2 ∂(μ n : Measure E)) ≤ B)
    (hνB : (∫ x, ‖x‖ ^ 2 ∂(ν : Measure E)) ≤ B)
    {G : E → ℂ} (hG : Continuous G) (hG1 : ∀ x, ‖G x‖ ≤ 1) :
    Tendsto (fun n => ∫ x, (F n x : ℂ) * G x ∂(μ n : Measure E)) atTop
      (𝓝 (∫ x, (f x : ℂ) * G x ∂(ν : Measure E))) := by
  have hH (H : E → ℝ) (hH : Continuous H) (hH1 : ∀ x, |H x| ≤ 1) :
      Tendsto (fun n => ∫ x, F n x * H x ∂(μ n : Measure E)) atTop
        (𝓝 (∫ x, f x * H x ∂(ν : Measure E))) := by
    have hnm (n : ℕ) := score_sq_bound (hF n) (h0 n) hH hH1 (hi n)
    have hνm := score_sq_bound hf hf0 hH hH1 hνi
    refine criticalFlow_movingAverages hμ (fun n => (hF n).continuous.mul hH)
      (hf.continuous.mul hH) ?_ (fun n => (hnm n).1) hνm.1
      (fun n => (hnm n).2.trans (mul_le_mul_of_nonneg_left (hB n) (sq_nonneg _)))
      (hνm.2.trans (mul_le_mul_of_nonneg_left hνB (sq_nonneg _)))
    intro s hs
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht s hs) ε hε] with n hn x hx
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    exact ((mul_le_mul_of_nonneg_left (hH1 x) (abs_nonneg _)).trans_eq (mul_one _)).trans_lt
      (by simpa only [Real.dist_eq] using hn x hx)
  have hc : ∀ (ℓ : E → ℝ), Continuous ℓ → ∀ (ξ : ProbabilityMeasure E),
      MemLp ℓ 2 ξ → Integrable (fun x => (ℓ x : ℂ) * G x) ξ := by
    intro ℓ hℓ ξ hℓi
    refine ((hℓi.integrable (by norm_num)).norm).mono'
      ((Complex.continuous_ofReal.comp hℓ).mul hG).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hG1 x) (norm_nonneg (ℓ x))
  have hiF (n : ℕ) : Integrable (fun x => (F n x : ℂ) * G x) (μ n) := by
    apply hc _ (hF n).continuous
    rw [memLp_two_iff_integrable_sq_norm (hF n).continuous.aestronglyMeasurable]
    simpa only [mul_one, sq_abs, Real.norm_eq_abs] using
      (score_sq_bound (hF n) (h0 n) continuous_const (fun _ => abs_one.le) (hi n)).1
  have hif : Integrable (fun x => (f x : ℂ) * G x) ν := by
    apply hc _ hf.continuous
    rw [memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable]
    simpa only [mul_one, sq_abs, Real.norm_eq_abs] using
      (score_sq_bound hf hf0 continuous_const (fun _ => abs_one.le) hνi).1
  have hRe := hH (fun x => (G x).re) (Complex.continuous_re.comp hG)
    (fun x => (Complex.abs_re_le_norm _).trans (hG1 x))
  have hIm := hH (fun x => (G x).im) (Complex.continuous_im.comp hG)
    (fun x => (Complex.abs_im_le_norm _).trans (hG1 x))
  have hR (ℓ : ℝ → ℂ) (hℓ : Continuous ℓ) {F : ℕ → ℝ} {f : ℝ}
      (h : Tendsto F atTop (𝓝 f)) : Tendsto (fun n => ℓ (F n)) atTop (𝓝 (ℓ f)) :=
    hℓ.continuousAt.tendsto.comp h
  have he (ξ : ProbabilityMeasure E) (V : E → ℝ)
      (hV : Integrable (fun x => (V x : ℂ) * G x) ξ) :
      (∫ x, (V x : ℂ) * G x ∂(ξ : Measure E)) =
        (↑(∫ x, V x * (G x).re ∂(ξ : Measure E)) : ℂ) +
          (↑(∫ x, V x * (G x).im ∂(ξ : Measure E)) : ℂ) * Complex.I := by
    have hh := (integral_re_add_im hV).symm
    change _ = (↑(∫ x, RCLike.re ((V x : ℂ) * G x) ∂(ξ : Measure E)) : ℂ) +
      (↑(∫ x, RCLike.im ((V x : ℂ) * G x) ∂(ξ : Measure E)) : ℂ) * Complex.I at hh
    simpa only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] using hh
  simp_rw [he (μ _) _ (hiF _), he ν f hif]
  exact (hR _ Complex.continuous_ofReal hRe).add ((hR _ Complex.continuous_ofReal hIm).mul_const Complex.I)

/-- Subsequence identification for the scores in Proposition 9.5.
For each finite Fourier test, the right side of the finite-volume
integration-by-parts identity supplies the limit of its score pairing. -/
public theorem criticalFlow_score_limit {ι : Type*} [Countable ι]
    [MeasurableSpace ((lp (fun _ : ι => ℝ) 1))] [BorelSpace ((lp (fun _ : ι => ℝ) 1))]
    {μ : ℕ → ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))} {ν : ProbabilityMeasure ((lp (fun _ : ι => ℝ) 1))}
    [(ν : Measure ((lp (fun _ : ι => ℝ) 1))).IsOpenPosMeasure]
    (hμ : Tendsto μ atTop (𝓝 ν))
    {F : ℕ → (lp (fun _ : ι => ℝ) 1) → ℝ} {K : ℝ≥0} (hF : ∀ n, LipschitzWith K (F n))
    (h0 : ∀ n, F n 0 = 0)
    (hi : ∀ n, Integrable (fun x : (lp (fun _ : ι => ℝ) 1) => ‖x‖ ^ 2) (μ n))
    (hνi : Integrable (fun x : (lp (fun _ : ι => ℝ) 1) => ‖x‖ ^ 2) ν)
    {B : ℝ} (hB : ∀ n, (∫ x : (lp (fun _ : ι => ℝ) 1), ‖x‖ ^ 2 ∂(μ n : Measure ((lp (fun _ : ι => ℝ) 1)))) ≤ B)
    (hνB : (∫ x : (lp (fun _ : ι => ℝ) 1), ‖x‖ ^ 2 ∂(ν : Measure ((lp (fun _ : ι => ℝ) 1)))) ≤ B)
    (hTests : ∀ (s : Finset ι) (a : ι → ℝ), ∃ L : ℂ,
      Tendsto (fun n => ∫ x : (lp (fun _ : ι => ℝ) 1), (F n x : ℂ) *
        Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I) ∂(μ n : Measure ((lp (fun _ : ι => ℝ) 1))))
        atTop (𝓝 L)) :
    ∃ f : (lp (fun _ : ι => ℝ) 1) → ℝ, LipschitzWith K f ∧ f 0 = 0 ∧
      ∀ s : Set ((lp (fun _ : ι => ℝ) 1)), IsCompact s → TendstoUniformlyOn F f atTop s := by
  let : SeparableSpace ((lp (fun _ : ι => ℝ) 1)) := criticalFlow_separableField
  let : SecondCountableTopology ((lp (fun _ : ι => ℝ) 1)) := UniformSpace.secondCountable_of_separable _
  let pair (s : Finset ι) (a : ι → ℝ) (x : (lp (fun _ : ι => ℝ) 1)) :=
    Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I)
  have hp (s : Finset ι) (a : ι → ℝ) : Continuous (pair s a) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun i _ =>
        continuous_const.mul (lp.evalCLM ℝ (fun _ : ι => ℝ) 1 i).continuous)).mul continuous_const)
  have hp1 (s : Finset ι) (a : ι → ℝ) (x : (lp (fun _ : ι => ℝ) 1)) : ‖pair s a x‖ ≤ 1 :=
    (Complex.norm_exp_ofReal_mul_I _).le
  have hInt {f : (lp (fun _ : ι => ℝ) 1) → ℝ} (hf : LipschitzWith K f) (hf0 : f 0 = 0) :
      Integrable f (ν : Measure ((lp (fun _ : ι => ℝ) 1))) := by
    refine (show MemLp f 2 (ν : Measure ((lp (fun _ : ι => ℝ) 1))) from ?_).integrable (by norm_num)
    rw [memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable]
    simpa only [mul_one, sq_abs, Real.norm_eq_abs] using
      (score_sq_bound hf hf0 continuous_const (fun _ => abs_one.le) hνi).1
  have hpair {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {f : (lp (fun _ : ι => ℝ) 1) → ℝ}
      (hf : LipschitzWith K f) (hf0 : f 0 = 0)
      (ht : ∀ s : Set ((lp (fun _ : ι => ℝ) 1)), IsCompact s → TendstoUniformlyOn (F ∘ r) f atTop s)
      (s : Finset ι) (a : ι → ℝ) :
      Tendsto (fun n => ∫ x : (lp (fun _ : ι => ℝ) 1), (F n x : ℂ) * pair s a x ∂(μ n : Measure ((lp (fun _ : ι => ℝ) 1))))
        atTop (𝓝 (∫ x : (lp (fun _ : ι => ℝ) 1), (f x : ℂ) * pair s a x ∂(ν : Measure ((lp (fun _ : ι => ℝ) 1))))) := by
    obtain ⟨L, hL⟩ := hTests s a
    have hh := score_pair_tendsto (hμ.comp hr) (fun n => hF (r n)) (fun n => h0 (r n))
      hf hf0 ht (fun n => hi (r n)) hνi (fun n => hB (r n)) hνB (hp s a) (hp1 s a)
    rwa [tendsto_nhds_unique (hL.comp hr) hh] at hL
  obtain ⟨f, hf, hf0, r, hr, hlim⟩ := criticalFlow_scoreSubsequence 0 hF h0
  refine ⟨f, hf, hf0, fun s hs => ?_⟩
  apply tendstoUniformlyOn_iff_restrict.mpr
  let R (v : (lp (fun _ : ι => ℝ) 1) → ℝ) : UniformFun s ℝ := UniformFun.ofFun (s.domRestrict v)
  apply (UniformFun.tendsto_iff_tendstoUniformly (F := R ∘ F) (f := R f)).mp
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨g, hg, hg0, u, hu, hgLim⟩ :=
    criticalFlow_scoreSubsequence 0 (F := F ∘ t) (fun n => hF (t n)) (fun n => h0 (t n))
  have he : f = g := criticalFlow_score_unique hf.continuous hg.continuous
    (hInt hf hf0) (hInt hg hg0) fun w a =>
      tendsto_nhds_unique (hpair hr.tendsto_atTop hf hf0 hlim w a)
        (hpair (ht.comp hu.tendsto_atTop) hg hg0 hgLim w a)
  refine ⟨u, ?_⟩
  rw [he]
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  exact tendstoUniformlyOn_iff_restrict.mp (hgLim s hs)

end Phi44.Proofs

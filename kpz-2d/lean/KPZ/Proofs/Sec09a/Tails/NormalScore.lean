module

public import KPZ.Statements.Sec09a.Tails
import KPZ.Proofs.Sec09a.Tails.GaussianFacts
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Convex.Continuous

/-!
# Lemma 9.1 (normal scores): the proofs of both parts

Proof of `KPZ.NormalScore.partA.Stmt` and `KPZ.NormalScore.partB.Stmt`,
by the secants of the concave normal score `g`:
`g(m) = 0` (the median, and continuity of `g`), `g(y) ≤ u` from `P[Y > y] ≥ p`, and
`g(m + B) ≥ √Q` from `N̄(√Q) ≥ e^{-Q}`.

The strict increase and continuity of the normal distribution function are taken from
`KPZ.Ehrhard.EhrhardType`, adapted from `NormalCDF.lean` in
https://github.com/scottnarmstrong/Critical2DKPZ.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace KPZ.Tails

private theorem real_gt_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (a : ℝ) :
    P.real {ω | a < Y ω} = 1 - P.real {ω | Y ω ≤ a} := by
  have : {ω | a < Y ω} = {ω | Y ω ≤ a}ᶜ := by ext; simp
  rw [this, probReal_compl_eq_one_sub (measurableSet_le hY measurable_const)]

private theorem real_lt_eq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (a : ℝ) :
    P.real {ω | Y ω < a} = 1 - P.real {ω | a ≤ Y ω} := by
  have : {ω | Y ω < a} = {ω | a ≤ Y ω}ᶜ := by ext; simp
  rw [this, probReal_compl_eq_one_sub (measurableSet_le measurable_const hY)]

private theorem real_le_mono {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) {a b : ℝ} (hab : a ≤ b) : P.real {ω | Y ω ≤ a} ≤ P.real {ω | Y ω ≤ b} :=
  measureReal_mono (fun ω hω => le_trans hω hab)

/-- The normal score is nonnegative to the right of the median. -/
private theorem score_nonneg {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) {g : ℝ → ℝ}
    (hcdf : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x)) {m : ℝ}
    (hm : 1 / 2 ≤ P.real {ω | Y ω ≤ m}) {x : ℝ} (hx : m ≤ x) : 0 ≤ g x := by
  have h1 := (real_le_mono P Y hx).trans_eq' rfl
  have h2 : cdf (gaussianReal 0 1) 0 ≤ cdf (gaussianReal 0 1) (g x) := by
    rw [stdNormal_cdf_zero, ← hcdf]; linarith
  exact (KPZ.Ehrhard.EhrhardType.strictMono_standardGaussian_cdf.le_iff_le).1 h2

/-- The normal score vanishes at the median. -/
private theorem score_median {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ univ g) (hcdf : ∀ x, P.real {ω | Y ω ≤ x} = cdf (gaussianReal 0 1) (g x))
    {m : ℝ} (hm1 : 1 / 2 ≤ P.real {ω | Y ω ≤ m}) (hm2 : 1 / 2 ≤ P.real {ω | m ≤ Y ω}) :
    g m = 0 := by
  have hge := score_nonneg P Y hcdf hm1 le_rfl
  have hcont : Continuous g := continuousOn_univ.1 (hg.continuousOn isOpen_univ)
  have hΦ := KPZ.Ehrhard.EhrhardType.continuous_standardGaussian_cdf
  have hlt : P.real {ω | Y ω < m} ≤ 1 / 2 := by rw [real_lt_eq P Y hY]; linarith
  have hlim : Tendsto (fun ε : ℝ => cdf (gaussianReal 0 1) (g (m - ε))) (𝓝[>] 0)
      (𝓝 (cdf (gaussianReal 0 1) (g m))) := by
    have : Continuous fun ε : ℝ => cdf (gaussianReal 0 1) (g (m - ε)) :=
      hΦ.comp (hcont.comp (continuous_const.sub continuous_id))
    have h0 := this.tendsto 0
    simp only [sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hle : cdf (gaussianReal 0 1) (g m) ≤ 1 / 2 := by
    refine le_trans (le_of_tendsto hlim ?_) hlt
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hcdf]
    have hε' : 0 < ε := hε
    exact measureReal_mono (fun ω (hω : Y ω ≤ m - ε) => (show Y ω < m by linarith))
  have : cdf (gaussianReal 0 1) (g m) ≤ cdf (gaussianReal 0 1) 0 := by
    rw [stdNormal_cdf_zero]; exact hle
  exact le_antisymm ((KPZ.Ehrhard.EhrhardType.strictMono_standardGaussian_cdf.le_iff_le).1 this)
    hge

theorem normalScore_partA_aux : NormalScore.partA.Stmt := by
  intro Ω _ P _ Y hY g hg hcdf m hm1 _ x y z p hmx hxy hyz _ _ hpy u hu
  have hΦ := KPZ.Ehrhard.EhrhardType.strictMono_standardGaussian_cdf
  have hgx := score_nonneg P Y hcdf hm1 hmx
  have hgy : g y ≤ u := by
    rw [real_gt_eq P Y hY, hcdf] at hpy
    refine (hΦ.le_iff_le).1 ?_
    linarith
  have hsec := concave_secant hg hxy.le hyz
  have hyx : 0 < y - x := by linarith
  have hgz : g z ≤ u * (z - x) / (y - x) := by
    rw [le_div_iff₀ hyx]
    have h1 : (z - y) * g x ≥ 0 := mul_nonneg (by linarith) hgx
    have h2 : (z - x) * g y ≤ (z - x) * u := mul_le_mul_of_nonneg_left hgy (by linarith)
    linarith only [hsec, h1, h2]
  rw [real_gt_eq P Y hY, hcdf]
  have := hΦ.monotone hgz
  linarith

theorem normalScore_partB_aux : NormalScore.partB.Stmt := by
  intro Ω _ P _ Y hY g hg hcdf m hm1 hm2 B Q hB hQ hPB
  have hΦ := KPZ.Ehrhard.EhrhardType.strictMono_standardGaussian_cdf
  have hg0 := score_median P Y hY hg hcdf hm1 hm2
  have hQ0 : 0 ≤ Q := by linarith
  -- `g (m + B) ≥ √Q`
  have hgB : Real.sqrt Q ≤ g (m + B) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    rw [real_gt_eq P Y hY, hcdf] at hPB
    have h1 := hΦ hlt
    have h2 := exp_neg_le_tail_sqrt hQ
    linarith
  have hsqrt : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ0
  have htail : ∀ z : ℝ, 0 ≤ z →
      1 - cdf (gaussianReal 0 1) (z * Real.sqrt Q) ≤ Real.exp (-(Q * z ^ 2) / 2) := by
    intro z hz
    refine (tail_le_exp (mul_nonneg hz hsqrt)).trans_eq ?_
    congr 1
    have : (z * Real.sqrt Q) ^ 2 = Q * z ^ 2 := by rw [mul_pow, hsq2]; ring
    rw [this]
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · -- lower tail
    have hzB : 0 ≤ z * B := mul_nonneg hz hB.le
    have hsec := concave_secant hg (x := m - z * B) (y := m) (z := m + B)
      (sub_le_self m hzB) (le_add_of_nonneg_right hB.le)
    have hg1 : g (m - z * B) ≤ -(z * Real.sqrt Q) := by
      have : (m - (m - z * B)) = z * B := by ring
      have h3 : (m + B - (m - z * B)) = (1 + z) * B := by ring
      have h4 : (m + B - m) = B := by ring
      rw [this, h3, h4, hg0] at hsec
      have h5 := mul_le_mul_of_nonneg_left hgB hzB
      have : B * g (m - z * B) ≤ B * (-(z * Real.sqrt Q)) := by
        linarith only [hsec, h5]
      exact le_of_mul_le_mul_left this hB
    rw [hcdf]
    calc cdf (gaussianReal 0 1) (g (m - z * B))
        ≤ cdf (gaussianReal 0 1) (-(z * Real.sqrt Q)) := hΦ.monotone hg1
      _ = 1 - cdf (gaussianReal 0 1) (z * Real.sqrt Q) := stdNormal_cdf_neg _
      _ ≤ _ := htail z hz
  · -- upper tail
    have hg1 : z * Real.sqrt Q ≤ g (m + z * B) := by
      have hzB : 0 ≤ z * B := mul_nonneg hz hB.le
      have hsec := concave_secant hg (x := m) (y := m + z * B) (z := m + B)
        (le_add_of_nonneg_right hzB) (by linarith only [mul_le_of_le_one_left hB.le hz1])
      have e1 : (m + z * B - m) = z * B := by ring
      have e2 : (m + B - m) = B := by ring
      rw [e1, e2, hg0] at hsec
      have h5 := mul_le_mul_of_nonneg_left hgB hzB
      have : B * (z * Real.sqrt Q) ≤ B * g (m + z * B) := by linarith only [hsec, h5]
      exact le_of_mul_le_mul_left this hB
    rw [real_gt_eq P Y hY, hcdf]
    have := hΦ.monotone hg1
    have h7 := htail z hz
    linarith

end KPZ.Tails

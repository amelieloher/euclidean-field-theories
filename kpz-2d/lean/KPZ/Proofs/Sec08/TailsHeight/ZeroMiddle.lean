module

public import KPZ.Defs.Growth
public import Mathlib.Probability.Distributions.Exponential
import KPZ.Proofs.Sec08.TailsHeight.Distribution
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Foundations.Profile.Gaussian
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The zero-duration middle interval

For `t = s + 2` (Step 3 of the proof of Lemma 8.2) the height vanishes almost surely, and the
survival function is that of the exponential coordinate alone.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.TailsHeight

private theorem height_ae_zero_middle (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (s : ℝ) (x y : Plane) :
    (twoEndedHeight η d v ξ s (s + 2) x y) =ᵐ[P] 0 := by
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hI : Icc (s + 1) (s + 2 - 1) ∩ Icc s (s + 2) = {s + 1} := by
    rw [show s + 2 - 1 = s + 1 by ring, Icc_self, inter_eq_left]
    exact singleton_subset_iff.mpr ⟨by linarith, by linarith⟩
  have hz (X : Path) : pathProfile η d v l {s + 1} X = 0 := by
    have h := Foundations.Profile.inner_profile η hd hv hl (measurableSet_singleton (s + 1))
      (by simp) (measurableSet_singleton (s + 1)) (by simp) X X
    rw [inter_self] at h
    simpa using h
  have hm (ω : Ω) : twoEndedMass η d v ξ s (s + 2) x y ω =
      ENNReal.ofReal (Real.exp (ξ 0 ω)) := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    simp only [hI, weight, hz, measure_singleton, ENNReal.toReal_zero, mul_zero,
      zero_div, sub_zero, lintegral_const, measure_univ, mul_one]
  have hzero := hξ.ae_eval_smul_add 1 0 0
  simp only [smul_zero, add_zero, one_mul] at hzero
  filter_upwards [hzero, (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s (s + 2) le_rfl).1]
    with ω hω hh
  have he := congrArg (fun u : ℝ≥0∞ => Real.log u.toReal) ((hh x y).symm.trans (hm ω))
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.log_exp, Real.log_exp] at he
  change _ = 0
  exact he.trans (by linarith only [hω])

/-- The four estimates of the height assertion hold at duration two for any `C ≥ 1`. -/
public theorem height_bounds_zero_middle (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsWhiteNoise l ξ P) (s : ℝ) (x y : Plane)
    {C c : ℝ} (hC : 1 ≤ C) :
    let F : Ω → ℝ := twoEndedHeight η d v ξ s (s + 2) x y
    let A : ℝ := twoEndedGrowthSize η d v P ξ (s + 2 - s)
    ConcaveOn ℝ univ
        (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2}).toReal) ∧
    (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - (∫ ω', F ω' ∂P)| / A)) ∂P) ≤
      ENNReal.ofReal C ∧
    A ≤ C * (1 + ∫ ω, |F ω - (∫ ω', F ω' ∂P)| ∂P) ∧
    ∀ a b : ℝ, P {ω | F ω ∈ Icc a b} ≤ ENNReal.ofReal (C * (1 + (b - a)) / A) := by
  let F : Ω → ℝ := twoEndedHeight η d v ξ s (s + 2) x y
  let A : ℝ := twoEndedGrowthSize η d v P ξ (s + 2 - s)
  have hzero : F =ᵐ[P] 0 := height_ae_zero_middle η hd hv hdl hξ s x y
  have hbase := height_ae_zero_middle η hd hv hdl hξ 0 0 0
  rw [zero_add] at hbase
  have hA : A = 1 := by
    unfold A
    rw [twoEndedGrowthSize, show s + 2 - s = 2 by ring, variance_congr hbase]
    simp
  have hF : Measurable F :=
    (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s (s + 2) le_rfl).2.1 x y
  have hmean : ∫ ω, F ω ∂P = 0 := by rw [integral_congr_ae hzero]; exact integral_zero _ _
  have hsurv (z : ℝ) :
      Real.log ((P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2}).toReal = min 0 (-z) := by
    rw [exp_smoothed_survival P hF]
    have he : (∫⁻ ω, ENNReal.ofReal (min 1 (Real.exp (F ω - z))) ∂P) =
        ENNReal.ofReal (min 1 (Real.exp (-z))) := by
      have hc (b : ℝ≥0∞) : (∫⁻ _ : Ω, b ∂P) = b := by rw [lintegral_const, measure_univ, mul_one]
      rw [← hc (ENNReal.ofReal (min 1 (Real.exp (-z))))]
      apply lintegral_congr_ae
      filter_upwards [hzero] with ω hω
      simp only [hω, Pi.zero_apply, zero_sub]
    rw [he, ENNReal.toReal_ofReal (by positivity)]
    rcases le_total z 0 with hz | hz
    · rw [min_eq_left (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hz)), Real.log_one,
        min_eq_left (neg_nonneg.mpr hz)]
    · rw [min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)), Real.log_exp,
        min_eq_right (neg_nonpos.mpr hz)]
  change ConcaveOn ℝ univ (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ F p.1 + p.2}).toReal) ∧ _
  refine ⟨?_, ?_, ?_, fun a b => ?_⟩
  · simp_rw [hsurv]
    exact (concaveOn_const 0 convex_univ).inf (convexOn_id convex_univ).neg
  · change (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - (∫ ω', F ω' ∂P)| / A)) ∂P) ≤ _
    rw [hmean, hA]
    have hh : (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - 0| / 1)) ∂P) = 1 := by
      have hone : (∫⁻ _ : Ω, 1 ∂P) = 1 := by rw [lintegral_one, measure_univ]
      rw [← hone]
      apply lintegral_congr_ae
      filter_upwards [hzero] with ω hω
      simp only [hω, Pi.zero_apply, sub_zero, abs_zero, mul_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    rw [hh, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hC
  · change A ≤ C * (1 + ∫ ω, |F ω - (∫ ω', F ω' ∂P)| ∂P)
    have hpos : 0 ≤ ∫ ω, |F ω - (∫ ω', F ω' ∂P)| ∂P :=
      integral_nonneg fun _ => abs_nonneg _
    rw [hA]
    nlinarith only [hC, hpos, mul_nonneg (zero_le_one.trans hC) hpos]
  · change P {ω | F ω ∈ Icc a b} ≤ ENNReal.ofReal (C * (1 + (b - a)) / A)
    rw [hA, div_one]
    rcases le_or_gt a b with hab | hab
    · exact prob_le_one.trans (by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hn := mul_nonneg (zero_le_one.trans hC) (sub_nonneg.mpr hab)
        nlinarith only [hn, hC])
    · have he : {ω | F ω ∈ Icc a b} = ∅ := by rw [Icc_eq_empty hab.not_ge]; rfl
      rw [he, measure_empty]
      exact bot_le

end KPZ.TailsHeight

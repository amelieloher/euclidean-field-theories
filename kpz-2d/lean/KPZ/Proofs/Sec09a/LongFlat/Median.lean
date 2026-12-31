module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.CDF
import Mathlib.Tactic.Linarith

/-!
# Medians and means in the concentration window

Existence of a median for an arbitrary real distribution and the mean–median estimate used in
Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace KPZ.LongFlat

private theorem probabilityMedian (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ m : ℝ, 1 / 2 ≤ μ.real (Iic m) ∧ 1 / 2 ≤ μ.real (Ici m) := by
  let U := {x : ℝ | (1 / 2 : ℝ) ≤ cdf μ x}
  have hUn : U.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists
    exact ⟨x, hx.le⟩
  have hUb : BddBelow U := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot μ).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    refine ⟨x, fun y hy => le_of_not_gt fun hyx => ?_⟩
    exact hx.not_ge (hy.trans (monotone_cdf μ hyx.le))
  let m := sInf U
  refine ⟨m, ?_, ?_⟩
  · rw [← cdf_eq_real]
    have hlim := ((cdf μ).right_continuous m).mono Ioi_subset_Ici_self
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hmx : m < x := hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hUn hmx
    exact hy.trans (monotone_cdf μ hyx.le)
  · have hleft : leftLim (cdf μ : ℝ → ℝ) m ≤ 1 / 2 := by
      apply le_of_tendsto ((monotone_cdf μ).tendsto_leftLim m)
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      have hxm : x < m := hx
      have hn : x ∉ U := notMem_of_lt_csInf hxm hUb
      exact le_of_not_ge (show ¬ (1 / 2 ≤ cdf μ x) from hn)
    rw [measureReal_def, ← measure_cdf μ, (cdf μ).measure_Ici (tendsto_cdf_atTop μ)]
    rw [ENNReal.toReal_ofReal (by linarith)]
    linarith

/-- A real random variable admits a median even when its distribution has atoms. -/
theorem exists_heightMedian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    ∃ m : ℝ, 1 / 2 ≤ P.real {ω | X ω ≤ m} ∧ 1 / 2 ≤ P.real {ω | m ≤ X ω} := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2
    inferInstance
  obtain ⟨m, hm₁, hm₂⟩ := probabilityMedian (P.map X)
  refine ⟨m, ?_, ?_⟩
  · change 1 / 2 ≤ P.real (X ⁻¹' Iic m)
    rwa [map_measureReal_apply hX measurableSet_Iic] at hm₁
  · change 1 / 2 ≤ P.real (X ⁻¹' Ici m)
    rwa [map_measureReal_apply hX measurableSet_Ici] at hm₂

/-- The distance between the median and mean is at most twice the standard deviation. -/
theorem medianMeanDistance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {m : ℝ}
    (hm₁ : 1 / 2 ≤ P.real {ω | X ω ≤ m}) (hm₂ : 1 / 2 ≤ P.real {ω | m ≤ X ω}) :
    |m - ∫ ω, X ω ∂P| ≤ 2 * Real.sqrt (variance X P) := by
  let e := ∫ ω, X ω ∂P
  let d := |m - e|
  change d ≤ _
  by_contra! h
  have hd : 0 < d := (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)).trans_lt h
  let E := {ω | d ≤ |X ω - e|}
  have hE : 1 / 2 ≤ P.real E := by
    rcases le_total m e with he | he
    · refine hm₁.trans (measureReal_mono ?_)
      intro ω hω
      change d ≤ |X ω - e|
      change X ω ≤ m at hω
      rw [show d = e - m by dsimp only [d]; rw [abs_of_nonpos (sub_nonpos.mpr he)]; ring,
        abs_of_nonpos (sub_nonpos.mpr (hω.trans he))]
      linarith
    · refine hm₂.trans (measureReal_mono ?_)
      intro ω hω
      change d ≤ |X ω - e|
      change m ≤ X ω at hω
      rw [show d = m - e by exact abs_of_nonneg (sub_nonneg.mpr he),
        abs_of_nonneg (sub_nonneg.mpr (he.trans hω))]
      linarith
  have hcheb : P.real E ≤ variance X P / d ^ 2 := by
    have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hd)
    simpa only [Measure.real, ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
      using hc
  have hvar := (le_div_iff₀ (sq_pos_of_pos hd)).1 (hE.trans hcheb)
  have hsq := pow_lt_pow_left₀ h (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by decide : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _)] at hsq
  nlinarith only [hvar, hsq, sq_nonneg d]

end KPZ.LongFlat

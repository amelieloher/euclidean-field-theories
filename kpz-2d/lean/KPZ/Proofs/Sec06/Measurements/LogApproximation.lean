module

public import KPZ.Proofs.Sec06.Measurements.LogPolynomial
public import KPZ.Proofs.Sec06.Measurements.HeatRatio
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Measure.GiryMonad
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Applying Lemma 6.8 to the heat-ratio statistic in Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations

/-- Average of the heat ratio under the lifted time-two maximiser. -/
@[expose] public def heatStatistic (h : Height) : ℝ := ∫ y, heatRatio y ∂maximiser 2 h 0

public theorem heatStatistic_measurable : Measurable heatStatistic := by
  obtain ⟨hm, _, c, _, hc, _, hb⟩ := heatRatio_properties
  have hmax : Measurable (fun h : Height => maximiser 2 h 0) :=
    maximiserMeasurable.2.1.comp
      (f := fun h : Height => ((2, h), (0 : Plane)))
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have he (h : Height) : heatStatistic h =
      (∫⁻ y, ENNReal.ofReal (heatRatio y) ∂maximiser 2 h 0).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hc.le.trans (hb y).1) hm.aestronglyMeasurable
  rw [funext he]
  exact ((Measure.measurable_lintegral hm.ennreal_ofReal).comp hmax).ennreal_toReal

public theorem heatStatistic_bounds {c C : ℝ} (hc : 0 < c)
    (hb : ∀ x, c ≤ heatRatio x ∧ heatRatio x ≤ C) {h : Height} (hh : IsPeriodic 1 h) :
    heatStatistic h ∈ Icc c C := by
  obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic (by norm_num) ENNReal.one_lt_top (h
    := h) hh
  let : IsProbabilityMeasure (maximiser 2 h 0) := HeightHeat.maximiser_probability
    (by norm_num) h.continuous.measurable (fun y => (le_abs_self _).trans (hK y)) 0
  have hi : Integrable heatRatio (maximiser 2 h 0) :=
    Integrable.of_bound heatRatio_properties.1.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hc.le.trans (hb x).1)]
      exact (hb x).2)
  change (∫ y, heatRatio y ∂maximiser 2 h 0) ∈ Icc c C
  exact ⟨by simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_const c) hi (fun x => (hb x).1),
    by simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono hi (integrable_const C) (fun x => (hb x).2)⟩

private theorem log_polynomial_coefficients (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, |(logPolynomial k).coeff p| ≤ B := by
  classical
  let Q := logPolynomial k
  let B := ∑ p ∈ Q.support, |Q.coeff p|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, hB, fun p => ?_⟩
  by_cases hp : p ∈ Q.support
  · exact Finset.single_le_sum (fun q _ => abs_nonneg (Q.coeff q)) hp
  · change |Q.coeff p| ≤ B
    rw [show Q.coeff p = 0 from not_ne_iff.mp (fun h => hp (MvPolynomial.mem_support_iff.mpr h)),
      abs_zero]
    exact hB

private def emptyShape : ObservationShape := ⟨0, 0, 0, 0, 0, 0⟩

public theorem log_approximation (H : SampledFunctionExpansion.Stmt) (η : Mollifier) (k : ℕ) :
    ∃ U D : ℝ, 0 < U ∧ 0 < D ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace 1 → Ω → ℝ), IsRegularWhiteNoise 1 ξ P →
      ∀ d v, WeakCoupling η U d v → ∀ μ, IsStationaryLaw η d v 1 μ →
        let L (h : Height) := Real.log (heatStatistic h)
        let Q (h : Height) := MvPolynomial.eval (fun _ : Fin 1 => heatStatistic h) (logPolynomial k)
        Integrable L μ ∧ Integrable Q μ ∧
          |(∫ h, L h ∂μ) - (∫ h, Q h ∂μ)| ≤ D * referenceCoupling η d v ^ (k+1) := by
  obtain ⟨U, D, hU, hD, hApprox⟩ := H η k 1
  obtain ⟨hm, hp, c, C, hc, hC, hb⟩ := heatRatio_properties
  obtain ⟨B, hB, hQ⟩ := log_polynomial_coefficients k
  let M := 2 + C + B + |Real.log c| + |Real.log C|
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
  have hM₀ := zero_lt_one.trans_le hM
  have hMC : C ≤ M := by dsimp [M]; linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
  have hMB : B ≤ M := by dsimp [M]; linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
  have hM₂ : 2 ≤ M := by dsimp [M]; linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
  refine ⟨U, D * M ^ D, hU, by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hweak μ hμ L Q
  let : IsProbabilityMeasure μ := hμ.1
  let g (x : Fin 1 → ℝ) := Real.log (x 0)
  have hg : Measurable g := Real.measurable_log.comp (measurable_pi_apply 0)
  have hLm : Measurable L := Real.measurable_log.comp heatStatistic_measurable
  have hLbd : ∀ᵐ h ∂μ, |L h| ≤ M := by
    filter_upwards [hμ.2.1] with h hh
    have hz := heatStatistic_bounds hc hb hh.1
    have h₁ := Real.log_le_log hc hz.1
    have h₂ := Real.log_le_log (hc.trans_le hz.1) hz.2
    exact abs_le.mpr ⟨by dsimp [L, M]; linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)],
      by dsimp [L,M]; linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]⟩
  have hLi : Integrable L μ := Integrable.of_bound hLm.aestronglyMeasurable M
    (by simpa only [Real.norm_eq_abs] using hLbd)
  have hQi : Integrable Q μ := by
    simp_rw [Q, logPolynomial_eval]
    apply Integrable.neg
    apply integrable_finsetSum
    intro i _
    apply Integrable.div_const
    refine Integrable.of_bound ((measurable_const.sub heatStatistic_measurable).pow_const _).aestronglyMeasurable
      ((1 + C) ^ (i+1)) ?_
    filter_upwards [hμ.2.1] with h hh
    have hz := heatStatistic_bounds hc hb hh.1
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by
      rw [abs_one, abs_of_nonneg (hc.le.trans hz.1)]
      linarith only [hz.2])) _
  let ν := observationInputLaw μ P
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod (P.prod P)))
  let Z (z : Height × (Ω × Ω)) (_ : Fin 1) := heatStatistic z.1
  have hν : MeasurePreserving (Prod.fst : Height × (Ω × Ω) → Height) ν μ := measurePreserving_fst
  have hLbd' : ∀ᵐ z ∂ν, |L z.1| ≤ M := hν.quasiMeasurePreserving.ae hLbd
  have hLp : MemLp (fun z => g (Z z)) 4 ν :=
    MemLp.of_bound (hLm.comp measurable_fst).aestronglyMeasurable M
      (by simpa only [Real.norm_eq_abs] using hLbd')
  have h4 : (∫⁻ z, ‖g (Z z)‖ₑ ^ (4 : ℕ) ∂ν) ≤ ENNReal.ofReal (M ^ (4 : ℕ)) := by
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal (M ^ (4 : ℕ)) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hLbd'] with z hz
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) hz _)
      _ = _ := by
        rw [lintegral_const, measure_univ, mul_one]
  have hZ (z : Height × (Ω × Ω)) :
      (∫ x, heatRatio x ∂observationMaximiser η d v ξ 1 z (0 : Fin 4)) = heatStatistic z.1 := by
    norm_num [observationMaximiser, heatStatistic]
  let test : (Fin emptyShape.positions → Plane) → ℝ := fun X => ∏ _i : Fin emptyShape.positions, (1 : ℝ)
  have hTest (z : Height × (Ω × Ω)) :
      observationSampleIntegral η d v ξ 1 emptyShape test z = 1 := by
    let : ∀ i : Fin emptyShape.positions, IsProbabilityMeasure
        (observationMaximiser η d v ξ 1 z (emptyShape.group i)) := fun i => Fin.elim0 i
    have hi : (∫ X, test X ∂Measure.pi (fun i =>
        observationMaximiser η d v ξ 1 z (emptyShape.group i))) = 1 := by simp [test]
    unfold observationSampleIntegral
    rw [hi]
    simp [emptyShape]
  have h := hApprox Ω P 1 ξ hξ le_rfl ENNReal.one_lt_top d v hweak μ hμ 1 ⟨zero_le_one, le_rfl⟩
    M hM emptyShape (by decide) 1 le_rfl (fun _ => 0) (fun _ _ => 1)
    (fun i => Fin.elim0 i) (fun _ => heatRatio)
    (fun _ => ⟨hm, hp, fun x => ⟨hc.le.trans (hb x).1, (hb x).2.trans hMC⟩, heatRatio_free_mean⟩)
    g (logPolynomial k) hg
  dsimp only at h
  simp_rw [hZ] at h
  obtain ⟨_, herr⟩ := h hLp h4 (logPolynomial_degree k) (fun p => (hQ p).trans hMB)
    (fun z hz => (logPolynomial_remainder k z hz).trans (mul_le_mul_of_nonneg_right hM₂ (by positivity)))
  change |∫ z, (L z.1 - Q z.1) * observationSampleIntegral η d v ξ 1 emptyShape test z ∂ν| ≤ _ at herr
  simp only [hTest, mul_one, ν, observationInputLaw] at herr
  change |∫ z, (L - Q) z.1 ∂μ.prod (P.prod P)| ≤ _ at herr
  rw [integral_fun_fst, probReal_univ, one_smul, integral_sub' hLi hQi] at herr
  exact ⟨hLi, hQi, herr⟩

end KPZ.MeasurementExpansion

module

public import KPZ.Proofs.Sec06.Measurements.LogApproximation
public import KPZ.Statements.Sec06.ObservationExpansion
import KPZ.Proofs.Sec06.Measurements.Observation
import KPZ.Proofs.Sec06.Futures.Variation
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import Mathlib.MeasureTheory.Integral.Pi
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Initial-position observations for the terms of the logarithm polynomial in
Step 4 of the proof of Proposition 6.11. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.MeasurementExpansion

open Foundations Futures

private def initialShape (n : ℕ) : ObservationShape := ⟨n, 0, 0, 0, 0, 0⟩

private theorem initial_group (n : ℕ) (i : Fin (initialShape n).positions) :
    (initialShape n).group i = 0 := by
  have hi : (i : ℕ) < n := by simpa [initialShape, ObservationShape.positions] using i.isLt
  simp [ObservationShape.group, initialShape, hi]

private theorem initial_power {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace 1 → Ω → ℝ} {M : ℝ} {z : Height × (Ω × Ω)} (hz : IsPeriodic 1 z.1)
    (n : ℕ) (hB : ∀ x, |heatRatio x| ≤ M) :
    observationSampleIntegral η d v ξ 1 (initialShape n)
        (fun X => ∏ i, (1 - heatRatio (X i)) / (1 + M)) z =
      ((1 - heatStatistic z.1) / (1 + M)) ^ n := by
  obtain ⟨K, hK⟩ := KPZ.Foundations.Tools.bounded_of_periodic (by norm_num) ENNReal.one_lt_top (h
    := z.1) hz
  let : IsProbabilityMeasure (maximiser 2 z.1 0) := HeightHeat.maximiser_probability
    (by norm_num) z.1.continuous.measurable (fun x => (le_abs_self _).trans (hK x)) 0
  have hi : Integrable heatRatio (maximiser 2 z.1 0) :=
    Integrable.of_bound heatRatio_properties.1.aestronglyMeasurable M
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB x))
  have he : (∫ x, (1 - heatRatio x) / (1 + M) ∂maximiser 2 z.1 0) =
      (1 - heatStatistic z.1) / (1 + M) := by
    rw [integral_div, integral_sub (integrable_const _) hi]
    simp only [heatStatistic, integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold observationSampleIntegral
  simp only [initial_group, observationMaximiser,
    show (1 + 1 : ℝ) = 2 by norm_num]
  change ((smoothedHeight 1 _ 0 - smoothedHeight 2 _ 0) ^ 0) *
    ((smoothedHeight 1 _ 0 - smoothedHeight 2 _ 0) ^ 0) *
    (∫ X, ∏ i, (1 - heatRatio (X i)) / (1 + M)
      ∂Measure.pi (fun _ : Fin (initialShape n).positions => maximiser 2 z.1 0)) = _
  rw [pow_zero, pow_zero, mul_one, one_mul]
  have hpi := integral_fintype_prod_eq_pow (ι := Fin (initialShape n).positions)
    (μ := maximiser 2 z.1 0) (fun x => (1 - heatRatio x) / (1 + M))
  exact hpi.trans (by rw [he]; simp [initialShape, ObservationShape.positions])

public theorem log_moments (H : ObservationExpansion.Stmt) (η : Mollifier) (k : ℕ) :
    ∃ U D : ℝ, 0 < U ∧ 0 < D ∧ ∃ A : ℝ → ℕ → ℝ,
      (∀ d ∈ Ioc (0 : ℝ) 1, A d 0 = 0 ∧ ∀ j ≤ k, |A d j| ≤ D) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace 1 → Ω → ℝ), IsRegularWhiteNoise 1 ξ P →
        ∀ d v, WeakCoupling η U d v → ∀ μ, IsStationaryLaw η d v 1 μ →
          |(∫ h, MvPolynomial.eval (fun _ : Fin 1 => heatStatistic h) (logPolynomial k) ∂μ) -
            expansionPolynomial k (referenceCoupling η d v) (A d)| ≤
            D * referenceCoupling η d v ^ (k + 1) := by
  obtain ⟨U, _, C, hU, _, hC, hObs⟩ := H η k (2*k+1)
  obtain ⟨hm, hp, c, M, hc, hM, hb⟩ := heatRatio_properties
  have hB (x : Plane) : |heatRatio x| ≤ M := by
    rw [abs_of_pos (hc.trans_le (hb x).1)]
    exact (hb x).2
  let I := Finset.range (2*k+1)
  have hs (i : ℕ) (hi : i ∈ I) : (initialShape (i+1)).size ≤ 2*k+1 := by
    have := Finset.mem_range.mp hi
    simp [initialShape, ObservationShape.size, ObservationShape.positions]
    omega
  choose A B hMeas hFree hCmp hExp using fun i : I => hObs (initialShape (i+1)) (hs i i.2)
  let f (x : Plane) := (1 - heatRatio x) / (1 + M)
  have hf : Measurable f := (measurable_const.sub hm).div_const _
  have hfb (x : Plane) : |f x| ≤ 1 := by
    change |(1 - heatRatio x) / (1+M)| ≤ 1
    have hm₀ : 0 < 1 + M := by linarith
    rw [abs_div, abs_of_pos hm₀, div_le_one₀ hm₀]
    exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right (hB x) 1)
  let test (i : I) (X : Fin (initialShape (i+1)).positions → Plane) := ∏ j, f (X j)
  have htm (i : I) : Measurable (test i) :=
    Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)
  have htp (i : I) : IsPeriodicTest 1 (test i) := by
    intro β hβ X
    unfold test
    apply Finset.prod_congr rfl
    intro j _
    change f (X j + β j) = f (X j)
    exact congrArg (fun x : ℝ => (1-x)/(1+M)) (hp (β j) (hβ j) (X j))
  have htb (i : I) (X : Fin (initialShape (i+1)).positions → Plane) : |test i X| ≤ 1 := by
    change |∏ j, f (X j)| ≤ 1
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hfb (X j))
  let a (i : I) d j := integrateSigned (A i d 1 1 j) (test i)
  let w (i : I) := (1 + M) ^ ((i : ℕ) + 1) / ((i : ℝ) + 1)
  have hw (i : I) : 0 ≤ w i := by dsimp [w]; positivity
  let D := 1 + ∑ i : I, w i * C
  have hD : 0 < D := by
    dsimp [D]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) hC.le)
  let F d j := -(∑ i : I, w i * a i d j)
  have ht : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ha0 (d : ℝ) (hd : d ∈ Ioc (0 : ℝ) 1) (i : I) : a i d 0 = 0 := by
    let j₀ : Fin (initialShape (i+1)).positions := ⟨0, by simp [initialShape, ObservationShape.positions]⟩
    have hfree : (∫ x, f x ∂observationFreeLaw 1 (0 : Fin 4)) = 0 := by
      have hμ : observationFreeLaw 1 (0 : Fin 4) = maximiser 2 (0 : Height) 0 := by
        have hzero : smoothedHeight 2 (0 : Height) 0 = 0 := by
          simp only [smoothedHeight, ContinuousMap.zero_apply, Real.exp_zero, mul_one,
            HeightHeat.kernel_mass (by norm_num : (0 : ℝ) < 2) 0, Real.log_one]
        simp only [observationFreeLaw, show (1+1 : ℝ) = 2 by norm_num,
          maximiser, hzero, ContinuousMap.zero_apply, sub_zero, Real.exp_zero, mul_one]
        congr 1
        funext x
        simp only [heatKernel, zero_sub, norm_neg, ite_true]
      let : IsProbabilityMeasure (observationFreeLaw 1 (0 : Fin 4)) := by
        rw [hμ]
        exact HeightHeat.maximiser_probability (by norm_num) (by fun_prop) (C := 0)
          (fun _ => le_rfl) 0
      have hri : Integrable heatRatio (observationFreeLaw 1 (0 : Fin 4)) :=
        Integrable.of_bound hm.aestronglyMeasurable M
          (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB x))
      simp only [f, integral_div, integral_sub (integrable_const _) hri, integral_const, probReal_univ,
        smul_eq_mul, one_mul, heatRatio_free_mean, sub_self, zero_div]
    have hn := (hFree i 1 ht 1 le_rfl d hd.1 hd.2).2.2 0 (Nat.zero_le _) (fun _ => f)
      (fun _ => ⟨hf, fun b hbx x => congrArg (fun z : ℝ => (1-z)/(1+M)) (hp b hbx x), hfb⟩)
      {j₀} (fun j _ => by rw [initial_group]; exact hfree) (Or.inl (by simp))
    simpa only [a, test, ite_eq_right ENNReal.one_ne_top] using hn
  refine ⟨U, D, hU, hD, F, ?_, ?_⟩
  · intro d hd
    refine ⟨by simp [F, ha0 d hd], ?_⟩
    intro j hj
    have ha (i : I) : |a i d j| ≤ C := by
      have hAc := (hFree i 1 ht 1 le_rfl d hd.1 hd.2).1 j hj
      rw [ite_eq_right ENNReal.one_ne_top] at hAc
      have hv : weightedVariation 1 (A i d 1 1 j) ≤ ENNReal.ofReal C := by
        refine (lintegral_mono ?_).trans hAc
        intro X
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (div_nonneg (sq_nonneg _) hC.le))
      simpa only [one_mul] using variation_readout _ zero_le_one hC.le (htb i) hv
    change |-(∑ i : I, w i * a i d j)| ≤ D
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      (le_add_of_nonneg_left zero_le_one))
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (ha i) (hw i)
  · intro Ω _ P _ ξ hξ d v hweak μ hμ
    let : IsProbabilityMeasure μ := hμ.1
    let u := referenceCoupling η d v
    have hu := hweak.coupling_pos
    let Y (i : I) (h : Height) := ((1 - heatStatistic h) / (1+M)) ^ ((i : ℕ) + 1)
    have hY (i : I) : Integrable (Y i) μ ∧
        |(∫ h, Y i h ∂μ) - expansionPolynomial k u (a i d)| ≤ C * u ^ (k+1) := by
      obtain ⟨ν, hν, hνE⟩ := hExp i Ω P 1 ξ hξ le_rfl ENNReal.one_lt_top d v hweak μ hμ 1 ht
      obtain ⟨hi, hI⟩ := hν.2 (test i) (htm i) (htp i) (htb i)
      have hμP : MeasurePreserving (Prod.fst : Height × (Ω × Ω) → Height)
          (observationInputLaw μ P) μ := measurePreserving_fst
      have hEq : observationSampleIntegral η d v ξ 1 (initialShape (i+1)) (test i) =ᵐ[observationInputLaw μ P]
          (Y i ∘ Prod.fst) :=
        (hμP.quasiMeasurePreserving.ae hμ.2.1).mono fun z hz => initial_power hz.1 _ hB
      have hYm : Measurable (Y i) :=
        ((measurable_const.sub heatStatistic_measurable).div_const _).pow_const _
      have hYint : Integrable (Y i) μ := (hμP.integrable_comp hYm.aestronglyMeasurable).mp (hi.congr hEq)
      have hI' : integrateSigned ν (test i) = ∫ h, Y i h ∂μ :=
        hI.trans ((integral_congr_ae hEq).trans (by
          change (∫ z, Y i z.1 ∂μ.prod (P.prod P)) = _
          rw [integral_fun_fst, probReal_univ, one_smul]))
      refine ⟨hYint, ?_⟩
      have hh := expansion_readout hu.le hC.le zero_le_one (htm i) (htb i) hνE
      rwa [hI', one_mul] at hh
    have hQ (h : Height) : MvPolynomial.eval (fun _ : Fin 1 => heatStatistic h) (logPolynomial k) =
        -(∑ i : I, w i * Y i h) := by
      rw [logPolynomial_eval]
      congr 1
      rw [← Finset.sum_attach I]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w, Y]
      rw [div_pow]
      have hM₀ : (1 + M) ≠ 0 := by positivity
      have hi₀ : ((i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simp_rw [hQ]
    rw [integral_neg, integral_finsetSum _ (fun i _ => (hY i).1.const_mul (w i))]
    simp only [integral_const_mul]
    have he : expansionPolynomial k u (F d) = -(∑ i : I, w i * expansionPolynomial k u (a i d)) := by
      simp only [expansionPolynomial, F, smul_eq_mul, Finset.mul_sum, mul_neg,
        ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he, neg_sub_neg, abs_sub_comm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : (∑ i : I, |w i * (∫ h, Y i h ∂μ) - w i * expansionPolynomial k u (a i d)|) ≤
        ∑ i : I, w i * C * u ^ (k+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hY i).2 (hw i)
    exact hsum.trans (by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hu.le _))

end KPZ.MeasurementExpansion

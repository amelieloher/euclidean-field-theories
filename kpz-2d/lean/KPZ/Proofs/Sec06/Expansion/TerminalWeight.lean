module

public import KPZ.Defs.TrialOperators
public import KPZ.Proofs.Sec06.Expansion.FreeLaw
import KPZ.Proofs.Sec06.Expansion.Terminal
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.OneStep.Weights
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sec05.Comparison.Measure
import Mathlib.Probability.Kernel.MeasurableIntegral
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The terminal sample-law estimate of Step 1 of the proof of Theorem 6.4. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.Expansion

private theorem torusNorm_le_norm (l : ℝ≥0∞) (x : Plane) :
    torusNorm l x ≤ ‖x‖ := by
  have h : (0 : Plane) ∈ lattice l := ⟨0, by ext i; simp⟩
  simpa only [torusNorm, dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x) h

private theorem scaled_norm_bound (l : ℝ≥0∞) {a : ℝ} (ha : 0 < a) (x : Plane) :
    a⁻¹ * torusNorm l x ≤ 1 + ‖a⁻¹ • x‖ ^ 2 := by
  calc
    _ ≤ a⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left (torusNorm_le_norm l x) (inv_nonneg.mpr ha.le)
    _ = ‖a⁻¹ • x‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    _ ≤ _ := by nlinarith only [sq_nonneg (‖a⁻¹ • x‖ - 1 / 2)]

private theorem mean_tuple_weight {β : Type} [MeasurableSpace β] {μ : Measure β}
    [IsProbabilityMeasure μ] {κ : Kernel β Plane} [IsMarkovKernel κ]
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {a : ℝ} (ha : 0 < a)
    {C : ℝ} (hC : Integrable (fun h => ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂κ h) μ)
    (hC' : (∫ h, ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂κ h ∂μ) ≤ C)
    (hrow : ∀ᵐ h ∂μ, Integrable (fun y => ‖a⁻¹ • y‖ ^ 2) (κ h))
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    (hb : ∀ X, |f X| ≤ 1 + a⁻¹ * ∑ i, torusNorm l (X i)) :
    |∫ h, ∫ X, f X ∂Measure.pi (fun _ : Fin n => κ h) ∂μ| ≤ 1 + n * (1 + C) := by
  let K : Kernel β (Fin n → Plane) :=
    ⟨fun h => Measure.pi (fun _ => κ h), Comparison.measurable_probability_pi κ n⟩
  let _ : IsMarkovKernel K := ⟨fun h => inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => κ h)))⟩
  let g (h : β) := ∫ X, f X ∂K h
  have hg : Measurable g := (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
  let B : ℝ := 1 + a⁻¹ * (n * l.toReal)
  have hB (X : Fin n → Plane) : |f X| ≤ B := by
    refine (hb X).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.mpr ha.le)) _)
    calc
      _ ≤ ∑ _ : Fin n, l.toReal := Finset.sum_le_sum fun i _ =>
        OneStep.torusNorm_le_side (zero_lt_one.trans_le hl) hlt (X i)
      _ = _ := by simp
  have hb' (h : β) : ‖g h‖ ≤ B := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (ae_of_all (K h) fun X => (Real.norm_eq_abs _).trans_le (hB X))
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hb')
  let F (h : β) : ℝ := ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂κ h
  let G (h : β) : ℝ := 1 + n * (1 + F h)
  have hF : Integrable F μ := hC
  have hFn : Integrable (fun h => n * (1 + F h)) μ :=
    ((integrable_const (1 : ℝ)).add hF).const_mul _
  have hG : Integrable G μ := (integrable_const _).add hFn
  have hpoint : ∀ᵐ h ∂μ, ‖g h‖ ≤ G h := by
    filter_upwards [hrow] with h hh
    let V (X : Fin n → Plane) : ℝ := 1 + ∑ i, (1 + ‖a⁻¹ • X i‖ ^ 2)
    have hV (X) : |f X| ≤ V X := (hb X).trans (by
      rw [Finset.mul_sum]
      exact add_le_add_right (Finset.sum_le_sum fun i _ => scaled_norm_bound l ha (X i)) _)
    have hI (i : Fin n) : Integrable (fun X : Fin n → Plane => 1 + ‖a⁻¹ • X i‖ ^ 2) (K h) :=
      (measurePreserving_eval (μ := fun _ : Fin n => κ h) i).integrable_comp_of_integrable
        ((integrable_const (1 : ℝ)).add hh)
    have hVint : Integrable V (K h) :=
      (integrable_const _).add (integrable_finsetSum _ fun i _ => hI i)
    calc
      ‖g h‖ ≤ ∫ X, |f X| ∂K h := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := K h) f
      _ ≤ ∫ X, V X ∂K h := integral_mono
        (Integrable.of_bound (continuous_abs.measurable.comp hf).aestronglyMeasurable B
          (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_abs]; exact hB X))
        hVint hV
      _ = G h := by
        have hIeq (i : Fin n) :
            (∫ X : Fin n → Plane, 1 + ‖a⁻¹ • X i‖ ^ 2 ∂K h) = 1 + F h := by
          have he := measurePreserving_eval (μ := fun _ : Fin n => κ h) i
          have hm : Measurable (fun y : Plane => 1 + ‖a⁻¹ • y‖ ^ 2) := by fun_prop
          have hm' := integral_map (μ := K h) he.measurable.aemeasurable hm.aestronglyMeasurable
          change (∫ y : Plane, 1 + ‖a⁻¹ • y‖ ^ 2
            ∂(Measure.pi (fun _ : Fin n => κ h)).map (Function.eval i)) = _ at hm'
          rw [he.map_eq, integral_add (integrable_const _) hh, integral_const, probReal_univ,
            one_smul] at hm'
          exact hm'.symm
        change (∫ X, (fun _ : Fin n → Plane => (1 : ℝ)) X +
          (fun Y : Fin n → Plane => ∑ i, (1 + ‖a⁻¹ • Y i‖ ^ 2)) X ∂K h) = G h
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hI i),
          integral_const, probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hI i)]
        simp only [hIeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, G]
  change |∫ h, g h ∂μ| ≤ _
  calc
    _ ≤ ∫ h, ‖g h‖ ∂μ := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ h, G h ∂μ := integral_mono_ae hi.norm hG hpoint
    _ = 1 + n * (1 + ∫ h, F h ∂μ) := by
      change (∫ h, (fun _ : β => (1 : ℝ)) h + (fun y => n * ((fun _ : β => (1 : ℝ)) y + F y)) h ∂μ) = _
      rw [integral_add (integrable_const _) hFn,
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_add (integrable_const _) hF, integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hC' _) (by positivity)) _

/-- The expected norm of the terminal stationary sample law is bounded
uniformly in the number of recursion steps, before the schedule saturates. -/
public theorem terminalSampleWeight (η : Mollifier) :
    ∃ ū C : ℝ, 0 < ū ∧ 0 < C ∧
    ∀ {d v : ℝ} {l : ℝ≥0∞} {T : ℝ} {N n : ℕ} {μ : Measure Height},
      1 ≤ l → l < ⊤ → T ∈ Set.Icc (0 : ℝ) 1 → WeakCoupling η ū d v →
      referenceCoupling η d v * (1 + N) ≤ Real.pi / Real.log 2 →
      IsStationaryLaw η d v l μ → smoothingSchedule l T N ≤ l.toReal ^ 2 →
      ∀ ν : PositionMeasures n, IsStationarySampleLaw μ l (smoothingSchedule l T N) ν →
        weightedVariation (scheduleWeight l T N) ν ≤ ENNReal.ofReal (1 + n * (1 + C)) := by
  obtain ⟨ū, C, hū, hC, hmoment⟩ := terminalSecondMoment η
  refine ⟨ū, C, hū, hC, ?_⟩
  intro d v l T N n μ hl hlt hT hw hN hμ hsat ν hν
  let _ : IsProbabilityMeasure μ := hμ.1
  let s := smoothingSchedule l T N
  let a := Real.sqrt s
  have hs : 0 < s := zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨κ, hκ, hκeq⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl₀ hlt 0
  let _ : IsMarkovKernel κ := hκ
  obtain ⟨hi, hbound⟩ := hmoment hl hlt hT hw hN hμ hsat
  have heq : (fun h => ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂κ h) =ᵐ[μ]
      fun h : Height => ∫ y, ‖a⁻¹ • y‖ ^ 2 ∂maximiser s h 0 :=
    hμ.2.1.mono fun h hh => by
      dsimp only
      rw [hκeq h hh.1]
  have hrow : ∀ᵐ h ∂μ, Integrable (fun y => ‖a⁻¹ • y‖ ^ 2) (κ h) := by
    filter_upwards [hμ.2.1] with h hh
    have hc := (Foundations.smoothedHeightCalculus h
      (KPZ.Foundations.Tools.bounded_of_periodic hl₀ hlt hh.1) s hs).2.2.2.2.2.2.1 0
    rw [hκeq h hh.1]
    simpa only [norm_smul, mul_pow, sub_zero] using hc.1.const_mul (‖a⁻¹‖ ^ 2)
  obtain ⟨hm, hp, hn, B, hB⟩ := OneStep.scheduleWeight_data hl hlt T N n
  let D := max 1 B
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  rw [(Foundations.projectedPositionVariation.1 l hl hlt n).2.2.2.2.2 ν hν.1
    _ hm hp hn ⟨B,hB⟩]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hpf => iSup_le fun hbf => ?_
  let f' (X : Fin n → Plane) := D⁻¹ * f X
  have hf' : Measurable f' := hf.const_mul _
  have hp' : IsPeriodicTest l f' := fun β hβ X => congrArg (D⁻¹ * ·) (hpf β hβ X)
  have hb' (X : Fin n → Plane) : |f' X| ≤ 1 := by
    rw [show f' X = D⁻¹ * f X from rfl, abs_mul, abs_of_nonneg (inv_nonneg.mpr hD.le),
      ← div_eq_inv_mul, div_le_one₀ hD]
    exact (hbf X).trans ((hB X).trans (le_max_right _ _))
  have hf_eq (X) : f X = D • f' X := by
    simp only [f', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
  have htest : integrateSigned ν f = ∫ h, ∫ X, f X ∂Measure.pi (fun _ => κ h) ∂μ := by
    calc
      _ = D * integrateSigned ν f' := by
        conv_lhs => rw [funext hf_eq]
        exact VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ) D f'
      _ = D * ∫ h, ∫ X, f' X ∂Measure.pi (fun _ => κ h) ∂μ := by
        rw [hν.2 f' hf' hp' hb']
        congr 1
        apply integral_congr_ae
        exact hμ.2.1.mono fun h hh => by
          dsimp only
          rw [hκeq h hh.1]
      _ = _ := by
        conv_rhs => rw [funext hf_eq]
        simp only [smul_eq_mul, integral_const_mul]
  rw [htest]
  apply ENNReal.ofReal_le_ofReal
  apply mean_tuple_weight hl hlt ha (hi.congr heq.symm) ((integral_congr_ae heq).trans_le hbound)
    hrow hf
  intro X
  simpa only [scheduleWeight, min_eq_left hsat] using hbf X

private theorem freeWeight_before_saturation {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) (N n : ℕ)
    (hsat : smoothingSchedule l T N ≤ l.toReal ^ 2) :
    weightedVariation (scheduleWeight l T N) (freePositions l (smoothingSchedule l T N) n) ≤
      ENNReal.ofReal (1 + n * 3) := by
  let s := smoothingSchedule l T N
  let a := Real.sqrt s
  have hs : 0 < s := zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  let _ := freePositionLaw_probability hs
  let κ : Kernel Unit Plane := Kernel.const Unit (freePositionLaw s)
  let μ : Measure Unit := Measure.dirac ()
  have hrow : Integrable (fun y : Plane => ‖a⁻¹ • y‖ ^ 2) (freePositionLaw s) := by
    simpa only [norm_smul, mul_pow] using
      (freePositionLaw_secondMoment hs).1.const_mul (‖a⁻¹‖ ^ 2)
  have he : (∫ y : Plane, ‖a⁻¹ • y‖ ^ 2 ∂freePositionLaw s) = 2 := by
    simp only [norm_smul, mul_pow, integral_const_mul, (freePositionLaw_secondMoment hs).2,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_pow, a, Real.sq_sqrt hs.le]
    field_simp [hs.ne']
  have hh (h : Unit) : (∫ y : Plane, ‖a⁻¹ • y‖ ^ 2 ∂κ h) = 2 := by
    simpa only [κ, Kernel.const_apply] using he
  have hC : Integrable (fun h => ∫ y : Plane, ‖a⁻¹ • y‖ ^ 2 ∂κ h) μ :=
    (integrable_const (2 : ℝ)).congr (ae_of_all _ fun h => (hh h).symm)
  have hC' : (∫ h, ∫ y : Plane, ‖a⁻¹ • y‖ ^ 2 ∂κ h ∂μ) ≤ 2 := by
    simp only [hh, integral_const, probReal_univ, one_smul, le_refl]
  obtain ⟨hm, hp, hn, B, hB⟩ := OneStep.scheduleWeight_data hl hlt T N n
  let ν := freePositions l s n
  change weightedVariation (scheduleWeight l T N) ν ≤ _
  rw [(Foundations.projectedPositionVariation.1 l hl hlt n).2.2.2.2.2 ν
    (freePositions_projected hl hlt hs n) _ hm hp hn ⟨B,hB⟩]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hpf => iSup_le fun hbf => ?_
  have hπ := (Foundations.projectedPositionVariation.1 l hl hlt n).1
  rw [integrate_freePositions hl hlt hs,
    integral_map hπ.aemeasurable hf.aestronglyMeasurable]
  have htest (X) := OneStep.projection_test Foundations.projectedPositionVariation hl hlt hpf X
  simp only [htest]
  apply ENNReal.ofReal_le_ofReal
  have hb (X) : |f X| ≤ 1 + a⁻¹ * ∑ i, torusNorm l (X i) := by
    simpa only [scheduleWeight, min_eq_left hsat] using hbf X
  have hw := mean_tuple_weight (κ := κ) hl hlt ha hC hC'
    (ae_of_all _ fun h => by simpa only [κ, Kernel.const_apply] using hrow) hf hb
  simpa only [κ, Kernel.const_apply, integral_const, probReal_univ, one_smul,
    show (1 : ℝ) + 2 = 3 by norm_num] using hw

open scoped MeasureTheory in
private theorem mass_of_nonnegative {n : ℕ} (ν : PositionMeasures n) (hν : ∀ S, 0 ≤ ν S)
    (hν' : ν Set.univ = 1) : ν.totalVariation Set.univ = 1 := by
  have hp : (0 : PositionMeasures n) ≤[Set.univ] ν :=
    (VectorMeasure.le_restrict_univ_iff_le _ _).mpr (by
      intro S _
      exact hν S)
  rw [← SignedMeasure.toMeasureOfZeroLE_toSignedMeasure ν hp,
    SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure,
    SignedMeasure.toMeasureOfZeroLE_apply ν hp MeasurableSet.univ MeasurableSet.univ]
  simp only [Set.univ_inter]
  rw [← ENNReal.coe_one, ENNReal.coe_inj]
  exact NNReal.eq hν'

/-- The terminal stationary and free laws differ by a measure of bounded
weighted total variation. This bound is uniform across schedule saturation. -/
public theorem terminalDifference_bound (η : Mollifier) :
    ∃ ū C : ℝ, 0 < ū ∧ 0 < C ∧
    ∀ {d v : ℝ} {l : ℝ≥0∞} {T : ℝ} {N n : ℕ} {μ : Measure Height},
      1 ≤ l → l < ⊤ → T ∈ Set.Icc (0 : ℝ) 1 → WeakCoupling η ū d v →
      referenceCoupling η d v * (1 + N) ≤ Real.pi / Real.log 2 →
      IsStationaryLaw η d v l μ → ∀ A : PositionMeasures n,
        IsStationarySampleLaw μ l (smoothingSchedule l T N) A →
        (∀ S, 0 ≤ A S) → A Set.univ = 1 →
        weightedVariation (scheduleWeight l T N) (A - freePositions l (smoothingSchedule l T N) n) ≤
          ENNReal.ofReal (2 + n * C) := by
  obtain ⟨ū,C,hū,hC,hw⟩ := terminalSampleWeight η
  refine ⟨ū, C + 4, hū, by positivity, ?_⟩
  intro d v l T N n μ hl hlt hT hweak hN hμ A hA hpos hmass
  let B := freePositions l (smoothingSchedule l T N) n
  let W := scheduleWeight l T N (n := n)
  have hs : 0 < smoothingSchedule l T N :=
    zero_lt_one.trans_le (terminalSchedule_bounds hl hlt hT N).1
  apply (weightedVariation_sub W A B).trans
  rcases le_total (smoothingSchedule l T N) (l.toReal ^ 2) with h | h
  · have hA' := hw hl hlt hT hweak hN hμ h A hA
    have hB := freeWeight_before_saturation hl hlt hT N n h
    refine (add_le_add hA' hB).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · have hvA := terminalWeight_saturated hl hlt h A
    have hvB := terminalWeight_saturated hl hlt h B
    rw [mass_of_nonnegative A hpos hmass, mul_one] at hvA
    rw [show B.totalVariation Set.univ = 1 from freePositions_mass hl hlt hs n, mul_one] at hvB
    refine (add_le_add hvA hvB).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hC.le, Nat.cast_nonneg (α := ℝ) n]

end KPZ.Expansion

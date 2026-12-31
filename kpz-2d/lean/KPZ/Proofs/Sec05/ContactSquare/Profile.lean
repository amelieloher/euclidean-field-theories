module

import KPZ.Proofs.Common.Coupling
import KPZ.Proofs.Common.Autocorrelation
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Sec05.Trial.Multiplier
public import KPZ.Statements.Sec05.Contacts
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.DiskProblem.Matching
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Support and circular averaging for the reference multiplier

The annulus in the paragraph following (5.6) and the support used in
Step 2 of the proof of Proposition 5.13.
-/

open MeasureTheory

namespace KPZ.ContactSquare

private noncomputable def unitPoint (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

private theorem norm_unitPoint (θ : ℝ) : ‖unitPoint θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖Real.cos θ‖ ^ 2 + ‖Real.sin θ‖ ^ 2) = 1
  simp only [Real.norm_eq_abs, sq_abs]
  rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]

private theorem norm_unitPoint_add (θ : ℝ) (y : Plane) :
    ‖unitPoint θ + y‖ = ‖circleMap 0 1 θ + (⟨y 0, y 1⟩ : ℂ)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, circleMap_zero_re, circleMap_zero_im, one_mul]
  change Real.sqrt (‖Real.cos θ + y 0‖ ^ 2 + ‖Real.sin θ + y 1‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two]

private theorem norm_complexOfPlane (y : Plane) : ‖(⟨y 0, y 1⟩ : ℂ)‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [pow_two]

private theorem integral_log_unitPoint_add (y : Plane) (hy : ‖y‖ < 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖unitPoint θ + y‖) = 0 := by
  have hc : ‖(⟨y 0, y 1⟩ : ℂ)‖ < 1 := by rwa [norm_complexOfPlane]
  have hm := circleAverage_log_norm_sub_const₀
    (a := -(⟨y 0, y 1⟩ : ℂ)) (by simpa only [norm_neg] using hc)
  rw [Real.circleAverage_def] at hm
  simp only [sub_neg_eq_add, smul_eq_mul] at hm
  have h := (mul_eq_zero.mp hm).resolve_left (by positivity)
  simpa only [norm_unitPoint_add] using h

private theorem continuous_unitPoint : Continuous unitPoint := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private theorem average_profile_shift {η : Mollifier} {d v D : ℝ} {χ : Plane → ℝ}
    (hχ : IsDiskProfile η d v χ) (hdD : 2 * d ≤ D) (hD : 0 < D) (hD₁ : D ≤ 1 / 8)
    {y : Plane} (hy : ‖y‖ ≤ 1 / 8) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, χ (D • (unitPoint θ + y))) =
      gammaFactor η d v D := by
  have hn (θ : ℝ) : 7 / 8 ≤ ‖unitPoint θ + y‖ ∧ ‖unitPoint θ + y‖ ≤ 9 / 8 := by
    have hu := norm_add_le (unitPoint θ) y
    have hl' : 1 - ‖y‖ ≤ ‖unitPoint θ + y‖ := by
      have hh := norm_sub_norm_le (unitPoint θ) (-y)
      simpa only [norm_unitPoint, norm_neg, sub_neg_eq_add] using hh
    rw [norm_unitPoint] at hu
    exact ⟨by linarith, by linarith⟩
  have hd : d ≤ D := by linarith
  have he (θ : ℝ) : χ (D • (unitPoint θ + y)) =
      gammaFactor η d v D - referenceCoupling η d v / (2 * Real.pi) *
        Real.log ‖unitPoint θ + y‖ := by
    obtain ⟨hl, hu⟩ := hn θ
    have hn' : ‖D • (unitPoint θ + y)‖ = D * ‖unitPoint θ + y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hD.le]
    have hlow : d ≤ ‖D • (unitPoint θ + y)‖ := by
      rw [hn']
      linarith [mul_le_mul_of_nonneg_left hl hD.le]
    have hhigh : ‖D • (unitPoint θ + y)‖ ≤ 1 := by
      rw [hn']
      linarith [mul_le_mul_of_nonneg_left hu hD.le]
    rw [hχ.eq_gamma _ hlow hhigh]
    unfold gammaFactor
    rw [max_eq_left hlow, max_eq_left hd, hn']
    simp only [one_div, Real.log_inv, Real.log_mul hD.ne' (by linarith : ‖unitPoint θ + y‖ ≠ 0)]
    ring
  simp_rw [he]
  have hc : Continuous (fun θ : ℝ => Real.log ‖unitPoint θ + y‖) :=
    (continuous_unitPoint.add continuous_const).norm.log fun θ => by
      change ‖unitPoint θ + y‖ ≠ 0
      linarith [(hn θ).1]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_log_unitPoint_add y (by linarith), mul_zero, sub_zero, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0),
    one_mul]

private theorem circleProfile_vanishes (η : Mollifier) {x : Plane}
    (hx : ‖x‖ < 7 / 8 ∨ 9 / 8 < ‖x‖) : circleProfile η x = 0 := by
  have hz : (fun θ : ℝ => rescale (1 / 2) η.autocorr (x - unitPoint θ)) = 0 := by
    funext θ
    apply resolvent_rescale_autocorr_vanishes η (by norm_num)
    have h₁ := norm_sub_norm_le x (unitPoint θ)
    have h₂ := norm_sub_norm_le (unitPoint θ) x
    rw [norm_unitPoint] at h₁ h₂
    rw [norm_sub_rev] at h₂
    rcases hx with hx | hx <;> linarith
  change (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi,
    rescale (1 / 2) η.autocorr (x - unitPoint θ)) = 0
  rw [hz]
  change _ * (∫ θ in (0 : ℝ)..2 * Real.pi, (0 : ℝ)) = 0
  simp

public theorem referenceMultiplier_vanishes (η : Mollifier) {d v D : ℝ} (hD : 0 < D)
    (hdD : 2 * d ≤ D) {x : Plane} (hx : ‖x‖ < 7 / 8 * D ∨ 9 / 8 * D < ‖x‖) :
    referenceMultiplier η d v D x = 0 := by
  rw [referenceMultiplier, ite_eq_left hdD]
  unfold rescale
  have he : ‖D⁻¹ • x‖ = ‖x‖ / D := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), div_eq_inv_mul]
  rw [circleProfile_vanishes η (x := D⁻¹ • x), mul_zero, mul_zero]
  rw [he, div_lt_iff₀ hD, lt_div_iff₀ hD]
  exact hx

private theorem support_integrable {f : Plane → ℝ} (hf : Continuous f) (R : ℝ)
    (hz : ∀ x, R < ‖x‖ → f x = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport <|
    HasCompactSupport.intro' (isCompact_closedBall 0 R) Metric.isClosed_closedBall
      fun x hx => hz x (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)

private theorem integral_circleProfile_scaled {η : Mollifier} {d v D : ℝ} {χ : Plane → ℝ}
    (hχ : IsDiskProfile η d v χ) (hdD : 2 * d ≤ D) (hD : 0 < D) (hD₁ : D ≤ 1 / 8) :
    (∫ x, circleProfile η x * χ (D • x)) = gammaFactor η d v D := by
  let I := Set.Ioc (0 : ℝ) (2 * Real.pi)
  let K := Metric.closedBall (0 : Plane) (9 / 8)
  let ρ := rescale (1 / 2) η.autocorr
  let F (x : Plane) (θ : ℝ) := ρ (x - unitPoint θ) * χ (D • x)
  have hc : Continuous (Function.uncurry F) :=
    ((resolvent_continuous_rescale_autocorr η _).comp
      (continuous_fst.sub (continuous_unitPoint.comp continuous_snd))).mul
        (hχ.contDiff.continuous.comp ((continuous_const_smul D).comp continuous_fst))
  have hz (x : Plane) (hx : x ∉ K) (θ : ℝ) : F x θ = 0 := by
    have h := norm_add_le (x - unitPoint θ) (unitPoint θ)
    rw [sub_add_cancel, norm_unitPoint] at h
    have hx' : 9 / 8 < ‖x‖ := by
      simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    unfold F ρ
    rw [resolvent_rescale_autocorr_vanishes η (by norm_num) (by linarith), zero_mul]
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict K).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Subset.rfl Set.Ioc_subset_Icc_self)
  have hswap : (∫ x, ∫ θ in I, F x θ) = ∫ θ in I, ∫ x, F x θ := by
    calc
      _ = ∫ x in K, ∫ θ in I, F x θ := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        simp only [hz x hx, integral_zero]
      _ = ∫ θ in I, ∫ x in K, F x θ := integral_integral_swap hi
      _ = _ := by
        congr 1 with θ
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x hx θ
  have hshift (θ : ℝ) : (∫ x, F x θ) = ∫ y, ρ y * χ (D • (unitPoint θ + y)) := by
    rw [← integral_add_right_eq_self (fun x => F x θ) (unitPoint θ)]
    simp only [F, add_sub_cancel_right]
    simp only [add_comm _ (unitPoint θ)]
  let H (y : Plane) (θ : ℝ) := ρ y * χ (D • (unitPoint θ + y))
  have hHc : Continuous (Function.uncurry H) :=
    ((resolvent_continuous_rescale_autocorr η _).comp continuous_fst).mul
      (hχ.contDiff.continuous.comp
        ((continuous_const_smul D).comp ((continuous_unitPoint.comp continuous_snd).add continuous_fst)))
  have hHz (y : Plane) (hy : y ∉ Metric.closedBall (0 : Plane) (1 / 8)) (θ : ℝ) :
      H y θ = 0 := by
    have hy' : 1 / 8 < ‖y‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    unfold H ρ
    rw [resolvent_rescale_autocorr_vanishes η (by norm_num) (by linarith), zero_mul]
  have hHi : Integrable (Function.uncurry H) (volume.prod (volume.restrict I)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure Plane)), Measure.prod_restrict]
    have hcomp := hHc.continuousOn.integrableOn_compact
      (μ := (volume : Measure Plane).prod (volume : Measure ℝ))
      ((isCompact_closedBall (0 : Plane) (1 / 8)).prod (isCompact_Icc (a := 0)
        (b := 2 * Real.pi)))
    apply (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall (0 : Plane)
      (1 / 8) ×ˢ Set.univ) ?_).mp
    · rw [IntegrableOn, Measure.restrict_restrict
        (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)]
      exact hcomp.mono_set (fun p hp => ⟨hp.1.1, Set.Ioc_subset_Icc_self hp.2.2⟩)
    · intro p hp
      exact ⟨by
        by_contra hn
        exact hp (hHz p.1 hn p.2), Set.mem_univ _⟩
  have hρi : Integrable ρ :=
    support_integrable (resolvent_continuous_rescale_autocorr η _) (1 / 8) fun y hy =>
      resolvent_rescale_autocorr_vanishes η (by norm_num) (by linarith)
  have hρmass : (∫ y, ρ y) = 1 := by
    have h := resolvent_lintegral_rescale_autocorr η (d := 1 / 2) (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hρi
      (ae_of_all _ (resolvent_rescale_autocorr_nonneg η))] at h
    exact ENNReal.ofReal_eq_one.mp h
  have hinner (y : Plane) : (2 * Real.pi)⁻¹ * (∫ θ in I, H y θ) =
      ρ y * gammaFactor η d v D := by
    by_cases hy : ‖y‖ ≤ 1 / 8
    · unfold H
      rw [integral_const_mul, mul_left_comm, ← intervalIntegral.integral_of_le (by positivity)]
      rw [average_profile_shift hχ hdD hD hD₁ hy]
    · have hρzero : ρ y = 0 :=
        resolvent_rescale_autocorr_vanishes η (by norm_num) (by linarith [lt_of_not_ge hy])
      simp only [H, hρzero, zero_mul, integral_zero, mul_zero]
  calc
    _ = (2 * Real.pi)⁻¹ * ∫ x, ∫ θ in I, F x θ := by
      rw [← integral_const_mul]
      congr 1 with x
      unfold circleProfile
      rw [mul_assoc, intervalIntegral.integral_of_le (by positivity), ← integral_mul_const]
      rfl
    _ = (2 * Real.pi)⁻¹ * ∫ y, ∫ θ in I, H y θ := by
      rw [hswap]
      simp_rw [hshift]
      rw [integral_integral_swap hHi]
    _ = _ := by
      rw [← integral_const_mul]
      simp_rw [hinner]
      rw [integral_mul_const, hρmass, one_mul]

private theorem referenceMultiplier_mass {η : Mollifier} {d v D : ℝ} {χ : Plane → ℝ}
    (hχ : IsDiskProfile η d v χ) (hdD : 2 * d ≤ D) (hD : 0 < D) (hD₁ : D ≤ 1 / 8) :
    (∫ x, referenceMultiplier η d v D x * χ x) =
      referenceCoupling η (d / D) v * gammaFactor η d v D := by
  have he (x : Plane) : rescale D (circleProfile η) x * χ x =
      (D ^ 2)⁻¹ * (circleProfile η (D⁻¹ • x) * χ (D • (D⁻¹ • x))) := by
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul]
    exact mul_assoc _ _ _
  simp only [referenceMultiplier, ite_eq_left hdD, mul_assoc, integral_const_mul, he]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun x : Plane => circleProfile η x * χ (D • x)) _ (hR := inv_nonneg.mpr hD.le),
    finrank_euclideanSpace_fin, inv_pow, inv_inv,
    smul_eq_mul, ← mul_assoc (D ^ 2)⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hD.ne'), one_mul,
    integral_circleProfile_scaled hχ hdD hD hD₁]

/-- The signed multiplier has zero mass against the disk profile, and its absolute mass is
at most twice the coupling, as used in Step 2 of the proof of Proposition 5.13. -/
private theorem weighted_multiplier_difference {η : Mollifier} {d v D : ℝ} {χ : Plane → ℝ}
    (hχ : IsDiskProfile η d v χ) (hd : 0 < d) (hv : 0 ≤ v) (hdD : 2 * d ≤ D)
    (hD₁ : D ≤ 1 / 8) (hχ₀ : ∀ x : Plane, ‖x‖ ≤ 1 → 0 ≤ χ x)
    (hu₀ : 0 ≤ referenceCoupling η (d / D) v)
    (hu : referenceCoupling η (d / D) v * gammaFactor η d v D = referenceCoupling η d v)
    (hw : (∫ x, pairPotential η d v x * χ x) = referenceCoupling η d v) :
    let Δ := fun x => pairPotential η d v x - referenceMultiplier η d v D x
    Integrable (fun x => Δ x * χ x) ∧ (∫ x, Δ x * χ x) = 0 ∧
      (∫ x, |Δ x| * χ x) ≤ 2 * referenceCoupling η d v := by
  let w := pairPotential η d v
  let W := referenceMultiplier η d v D
  have hD : 0 < D := by linarith
  have hW : (∫ x, W x * χ x) = referenceCoupling η d v :=
    (referenceMultiplier_mass hχ hdD hD hD₁).trans hu
  have hwc : Continuous w :=
    continuous_const.mul (resolvent_continuous_rescale_autocorr η d)
  have hWc : Continuous W := by
    unfold W referenceMultiplier rescale
    rw [ite_eq_left hdD]
    exact continuous_const.mul (continuous_const.mul
      ((Trial.continuous_circleProfile η).comp (continuous_const_smul D⁻¹)))
  have hwz (x : Plane) (hx : d / 4 < ‖x‖) : w x = 0 := by
    unfold w pairPotential
    rw [resolvent_rescale_autocorr_vanishes η hd hx, mul_zero]
  have hWz (x : Plane) (hx : 9 / 8 * D < ‖x‖) : W x = 0 :=
    referenceMultiplier_vanishes η hD hdD (Or.inr hx)
  have hwi : Integrable (fun x => w x * χ x) :=
    support_integrable (hwc.mul hχ.contDiff.continuous) _ fun x hx => by
      rw [hwz x hx, zero_mul]
  have hWi : Integrable (fun x => W x * χ x) :=
    support_integrable (hWc.mul hχ.contDiff.continuous) _ fun x hx => by
      rw [hWz x hx, zero_mul]
  have hΔi : Integrable (fun x => (w x - W x) * χ x) := by
    simp_rw [sub_mul]
    exact hwi.sub hWi
  refine ⟨hΔi, ?_, ?_⟩
  · change (∫ x, (w x - W x) * χ x) = 0
    simp_rw [sub_mul]
    rw [integral_sub hwi hWi, hw, hW, sub_self]
  · have habs : Integrable (fun x => |w x - W x| * χ x) :=
      support_integrable ((hwc.sub hWc).abs.mul hχ.contDiff.continuous) 1 fun x hx => by
        rw [hwz x (by linarith), hWz x (by linarith), sub_self, abs_zero, zero_mul]
    change (∫ x, |w x - W x| * χ x) ≤ _
    calc
      _ ≤ ∫ x, w x * χ x + W x * χ x := by
        refine integral_mono habs (hwi.add hWi) fun x => ?_
        by_cases hx : ‖x‖ ≤ 1
        · rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (hχ₀ x hx)
          have hw' : 0 ≤ w x := mul_nonneg hv (resolvent_rescale_autocorr_nonneg η x)
          have hW' : 0 ≤ W x := by
            unfold W referenceMultiplier rescale
            rw [ite_eq_left hdD]
            exact mul_nonneg hu₀ (mul_nonneg (inv_nonneg.mpr (sq_nonneg D))
              (KPZ.circleProfile_nonneg η _))
          have ht := abs_sub_le (w x) (0 : ℝ) (W x)
          rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hw', abs_of_nonneg hW'] at ht
          exact ht
        · have hx' := lt_of_not_ge hx
          rw [hwz x (by linarith), hWz x (by linarith)]
          simp only [sub_zero, abs_zero, zero_mul, add_zero, le_refl]
      _ = _ := by rw [integral_add hwi hWi, hw, hW, two_mul]

/-- The choice of disk profile and matching coupling is uniform in the small cutoff. -/
public theorem exists_contact_square_profile (η : Mollifier) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ d v D : ℝ, WeakCoupling η u₀ d v →
    2 * d ≤ D → D ≤ 1 / 8 →
    ∃ χ : Plane → ℝ, IsDiskProfile η d v χ ∧
      (∀ x : Plane, ‖x‖ ≤ 1 → gammaFactor η d v ‖x‖ ≤ χ x) ∧
      let F := fun x => (pairPotential η d v x - referenceMultiplier η d v D x) * χ x
      Integrable F ∧ (∫ x, F x) = 0 ∧ (∫ x, |F x|) ≤ 2 * referenceCoupling η d v := by
  obtain ⟨v₁, _, hv₁, _, _, _, _, _, hdisk⟩ := diskProblem η
  refine ⟨v₁, hv₁, fun d v D hw hdD hD₁ => ?_⟩
  have hv := (Kernel.strength_le hw).trans hw.coupling_le
  obtain ⟨hid, χ, hc, hrad, _, _, _, hEq, hmass, hann, hin, _⟩ :=
    hdisk v hw.v_pos hv d hw.d_pos hw.d_le_one hw.below_pole
  have hχ : IsDiskProfile η d v χ := ⟨hc, hrad, hEq, hann⟩
  have hχ' (x : Plane) (hx : ‖x‖ ≤ 1) : gammaFactor η d v ‖x‖ ≤ χ x := by
    by_cases h : d ≤ ‖x‖
    · exact (hann x h hx).ge
    · simpa only [gammaFactor, max_eq_right (le_of_not_ge h), max_self] using (hin x (le_of_not_ge h)).1
  have hχ₀ x (hx : ‖x‖ ≤ 1) := (zero_le_one.trans (
    KPZ.one_le_gammaFactor hw hx)).trans (hχ' x hx)
  have hD : 0 < D := by linarith [hw.d_pos]
  have hdD' : d ≤ D := by linarith [hw.d_pos]
  have he : 0 < d / D := div_pos hw.d_pos hD
  have he₁ : d / D ≤ 1 := (div_le_one₀ hD).2 hdD'
  have hde : d ≤ d / D :=
    (le_div_iff₀ hD).2 (mul_le_of_le_one_right hw.d_pos.le (by linarith))
  have hp := (mul_le_mul_of_nonneg_left
    (Real.log_le_log (one_div_pos.mpr he) (one_div_le_one_div_of_le hw.d_pos hde))
    (by positivity : 0 ≤ (2 * Real.pi)⁻¹)).trans_lt hw.below_pole
  have heq := (hdisk v hw.v_pos hv (d / D) he he₁ hp).1
  have hu : 0 < referenceCoupling η (d / D) v := by
    apply one_div_pos.mp
    rw [heq]
    exact sub_pos.mpr hp
  have hlog : Real.log (1 / (d / D)) = Real.log (1 / d) - Real.log (1 / D) := by
    rw [show 1 / (d / D) = (1 / d) / (1 / D) by field_simp [hw.d_pos.ne', hD.ne'],
      Real.log_div (one_div_ne_zero hw.d_pos.ne') (one_div_ne_zero hD.ne')]
  rw [hlog] at heq
  have hmatching : referenceCoupling η (d / D) v * gammaFactor η d v D =
      referenceCoupling η d v := by
    have h := show 1 / referenceCoupling η (d / D) v =
        1 / referenceCoupling η d v + (2 * Real.pi)⁻¹ * Real.log (1 / D) by linarith only [heq, hid]
    simp only [gammaFactor, max_eq_left hdD']
    field_simp [hu.ne', hw.coupling_pos.ne', Real.pi_ne_zero] at h ⊢
    linear_combination -h
  obtain ⟨hi, hzero, habs⟩ :=
    weighted_multiplier_difference hχ hw.d_pos hw.v_pos.le hdD hD₁ hχ₀ hu.le hmatching hmass
  refine ⟨χ, hχ, hχ', hi, hzero, ?_⟩
  apply le_trans _ habs
  apply le_of_eq
  congr 1 with x
  rw [abs_mul]
  by_cases hx : ‖x‖ ≤ 1
  · rw [abs_of_nonneg (hχ₀ x hx)]
  · have hxp := lt_of_not_ge hx
    have hwz : pairPotential η d v x = 0 := by
      rw [pairPotential, resolvent_rescale_autocorr_vanishes η hw.d_pos
        (by linarith [hw.d_le_one]), mul_zero]
    have hWz := referenceMultiplier_vanishes (v := v) η hD hdD (x := x)
      (Or.inr (by linarith))
    simp only [hwz, hWz, sub_zero, abs_zero, zero_mul]

end KPZ.ContactSquare

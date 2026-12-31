module

import KPZ.Proofs.Sec05.Trial.Signed
import KPZ.Proofs.Common.Coupling
import KPZ.Proofs.Common.Autocorrelation
public import KPZ.Proofs.Sec05.Comparison.Measure
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec05.ContactSquare.Multiplier
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Kernel.Coupling
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.Prod
import KPZ.Proofs.Sec05.Grid
import KPZ.Proofs.Sec05.Trial.Multiplier
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec08.Resolvent.Mollifier

/-!
# Absolute bound for the multiplier difference

The two nonnegative multipliers give a bound in terms of the energy at cutoff
(d) and the density of pairs at distance (2D).
-/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace KPZ.Comparison

private theorem circle_uniform (η : Mollifier) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, circleProfile η x ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Plane) (9 / 8)).exists_bound_of_continuousOn
    (Trial.continuous_circleProfile η).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 9 / 8
  · exact (le_abs_self _).trans ((hB _ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _))
  · rw [Trial.circleProfile_vanishes η (lt_of_not_ge hx)]
    exact le_max_right _ _

private theorem reference_pointwise {η : Mollifier} {d v D B : ℝ} {l : ℝ≥0∞}
    (hdD : 2 * d ≤ D) (hD : 0 < D) (hD₁ : D ≤ 1 / 8) (hl : 1 ≤ l) (hlt : l < ⊤)
    (huD : 0 ≤ referenceCoupling η (d / D) v) (_hB : 0 ≤ B)
    (hcircle : ∀ x, circleProfile η x ≤ B) (x : Plane) :
    let W := periodize l (referenceMultiplier η d v D)
    0 ≤ W x ∧ W x ≤
      ({z : Plane | torusNorm l z ≤ 2 * D}).indicator
        (fun _ => referenceCoupling η (d / D) v * (D ^ 2)⁻¹ * B) x := by
  let f := referenceMultiplier η d v D
  let R : ℝ := 9 / 8 * D
  let M := referenceCoupling η (d / D) v * (D ^ 2)⁻¹ * B
  have hfR (y : Plane) (hy : R < ‖y‖) : f y = 0 :=
    ContactSquare.referenceMultiplier_vanishes η hD hdD (Or.inr hy)
  have hf₀ (y : Plane) : 0 ≤ f y := by
    simp only [f, referenceMultiplier, ite_eq_left hdD, rescale]
    exact mul_nonneg huD (mul_nonneg (by positivity) (KPZ.circleProfile_nonneg η _))
  have hfB (y : Plane) : f y ≤ M := by
    simp only [f, M, referenceMultiplier, ite_eq_left hdD, rescale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcircle _) (by positivity)) huD
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  change 0 ≤ periodize l f x ∧ _
  refine ⟨tsum_nonneg fun _ => hf₀ _, ?_⟩
  let E := {z : Plane | torusNorm l z ≤ 2 * D}
  change periodize l f x ≤ E.indicator (fun _ => M) x
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx]
    have hx' : torusNorm l x ≤ 2 * D := hx
    have h : torusNorm l x < 2 * D + D / 8 := hx'.trans_lt (by linarith)
    obtain ⟨β, hβ, hb⟩ := (Metric.infDist_lt_iff ⟨0, WeightAux.zero_mem_lattice l⟩).mp h
    rw [dist_eq_norm] at hb
    have he := WeightAux.periodize_add_lattice l f x (WeightAux.neg_mem_lattice hβ)
    rw [← sub_eq_add_neg] at he
    rw [← he, ContactSquare.periodize_eq_of_short_support hfR (by dsimp [R]; linarith)]
    exact hfB _
  · rw [indicator_of_notMem hx, ContactSquare.periodize_vanishes_of_torusNorm hfR]
    exact (show R ≤ 2 * D by dsimp [R]; linarith).trans_lt
        (lt_of_not_ge (show ¬ torusNorm l x ≤ 2 * D from hx))

private theorem pairing_lintegral (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hdl : ENNReal.ofReal d ≤ l)
    (A : Measure Plane) [IsProbabilityMeasure A] :
    (∫⁻ y : Plane × Plane, ENNReal.ofReal (torusPotential η d v l (y.1 - y.2)) ∂A.prod A) =
      ENNReal.ofReal (pairing η d v l A A) := by
  let f := fun y : Plane × Plane => torusPotential η d v l (y.1 - y.2)
  have hf : Measurable f := (moments_continuous_periodized_pairPotential η hd hl).measurable.comp
    (measurable_fst.sub measurable_snd)
  have hb (x : Plane × Plane) := moments_periodized_pairPotential_bounds η hd hv hl hdl (x.1 - x.2)
  have hi : Integrable f (A.prod A) := Trial.integrable_bounded hf (fun x => by
    change |periodize l (pairPotential η d v) (x.1 - x.2)| ≤ _
    rw [abs_of_nonneg (hb x).1]
    exact (hb x).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hb x).1),
    integral_prod _ hi]
  rfl

/-- An upper bound for the absolute multiplier integral, with the running
coupling at (D) retained in the second term. -/
public theorem exists_absolute_bound (η : Mollifier) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {u₀ d v D : ℝ} {l : ℝ≥0∞}, WeakCoupling η u₀ d v → 1 ≤ l → l < ⊤ →
        2 * d ≤ D → D ≤ 1 / 8 → 0 ≤ referenceCoupling η (d / D) v →
      ∀ A : Measure Plane, IsProbabilityMeasure A →
        absoluteMass (weight η d v D l) A ≤ ENNReal.ofReal
          (pairing η d v l A A +
            (K * referenceCoupling η (d / D) v) * pairDensity η l (2 * D) A) := by
  obtain ⟨B,hB,hcircle⟩ := circle_uniform η
  obtain ⟨C,hC⟩ := pairsAtDistance η
  let C₀ := max C 0
  refine ⟨4 * B * C₀, by positivity, ?_⟩
  intro u₀ d v D l hw hl hlt hdD hD₁ huD A hA
  have hD : 0 < D := by linarith [hw.d_pos]
  have hl₀ := zero_lt_one.trans_le hl
  have hdl := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  let W := periodize l (referenceMultiplier η d v D)
  let M := referenceCoupling η (d / D) v * (D ^ 2)⁻¹ * B
  let S := {y : Plane × Plane | torusNorm l (y.1 - y.2) ≤ 2 * D}
  have hS : MeasurableSet S := measurableSet_le
    ((continuous_infDist_pt (s := lattice l)).measurable.comp (measurable_fst.sub measurable_snd))
    measurable_const
  have hWm : Measurable (fun y : Plane × Plane => ENNReal.ofReal (W (y.1 - y.2))) :=
    ((Trial.continuous_multiplier η hw.d_pos hD hl₀ hlt).measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR := Energy.pairDensity_nonneg η (2 * D) l A
  have hclose := (hC l hl hlt (2 * D) (by positivity) (by linarith)).1 A A inferInstance inferInstance
  rw [← sq, Real.sqrt_sq hR] at hclose
  have hclose' : A.prod A S ≤ ENNReal.ofReal (C₀ * (2 * D)^2 * pairDensity η l (2 * D) A) :=
    hclose.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have hW : (∫⁻ y : Plane × Plane, ENNReal.ofReal (W (y.1 - y.2)) ∂A.prod A) ≤
      ENNReal.ofReal ((4 * B * C₀ * referenceCoupling η (d / D) v) * pairDensity η l (2 * D) A) := by
    calc
      _ ≤ ∫⁻ y, S.indicator (fun _ => ENNReal.ofReal M) y ∂A.prod A := by
        apply lintegral_mono
        intro y
        have hb := (reference_pointwise hdD hD hD₁ hl hlt huD hB hcircle (y.1 - y.2)).2
        let E := {z : Plane | torusNorm l z ≤ 2 * D}
        change W (y.1 - y.2) ≤ E.indicator (fun _ => M) (y.1 - y.2) at hb
        by_cases hy : y ∈ S
        · rw [indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (by simpa only [indicator_of_mem (show y.1 - y.2 ∈ E from hy)] using hb)
        · rw [indicator_of_notMem hy]
          exact (ENNReal.ofReal_eq_zero.mpr (by
            simpa only [indicator_of_notMem (show y.1 - y.2 ∉ E from hy)] using hb)).le
      _ = ENNReal.ofReal M * A.prod A S := by rw [lintegral_indicator hS, lintegral_const,
        Measure.restrict_apply_univ]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left hclose' bot_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul hM]
        congr 1
        dsimp [M]
        field_simp [hD.ne']
        ring
  calc
    _ ≤ ∫⁻ y : Plane × Plane, (ENNReal.ofReal (torusPotential η d v l (y.1 - y.2)) +
        ENNReal.ofReal (W (y.1 - y.2))) ∂A.prod A := by
      apply lintegral_mono
      intro y
      have hv := (moments_periodized_pairPotential_bounds η hw.d_pos hw.v_pos.le hl₀ hdl
        (y.1 - y.2)).1
      have hn := (reference_pointwise hdD hD hD₁ hl hlt huD hB hcircle (y.1 - y.2)).1
      change ENNReal.ofReal |weight η d v D l (y.1 - y.2)| ≤
        ENNReal.ofReal (periodize l (pairPotential η d v) (y.1 - y.2)) +
          ENNReal.ofReal (W (y.1 - y.2))
      rw [← ENNReal.ofReal_add hv hn]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans_eq (by simp only [torusPotential, abs_of_nonneg hv, abs_of_nonneg hn]))
    _ ≤ _ := by
      rw [lintegral_add_right _ hWm, pairing_lintegral η hw.d_pos hw.v_pos.le hl₀ hdl]
      refine (add_le_add_right hW _).trans_eq ?_
      have hp : 0 ≤ pairing η d v l A A := integral_nonneg fun _ => integral_nonneg fun _ =>
        (moments_periodized_pairPotential_bounds η hw.d_pos hw.v_pos.le hl₀ hdl _).1
      rw [ENNReal.ofReal_add hp (by positivity)]

private theorem lp_mul_bound {f : Height → ℝ} {μ : Measure Height} {p c B : ℝ} (hc : 0 ≤ c)
    (hB : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun h => c * f h) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (c * B) := by
  calc
    _ ≤ ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) μ := by
      change eLpNorm (c • f) (ENNReal.ofReal p) μ ≤ _
      simpa only [Real.enorm_eq_ofReal hc] using
        (eLpNorm_const_smul_le' (p := ENNReal.ofReal p) (μ := μ) (f := f) (c := c))
    _ ≤ _ := (mul_le_mul_of_nonneg_left hB bot_le).trans_eq (ENNReal.ofReal_mul hc).symm

/-- The uniform moment bound for the absolute multiplier mass at admissible times. -/
public theorem exists_absolute_lp (hE : MaximiserEnergy.Stmt) (η : Mollifier) (p : ℝ) (hp : 1 ≤ p) :
    ∃ u₀ K : ℝ, 0 < u₀ ∧ 0 ≤ K ∧
      ∀ {d v D s : ℝ} {l : ℝ≥0∞} {μ : Measure Height}, WeakCoupling η u₀ d v →
        1 ≤ l → l < ⊤ → IsStationaryLaw η d v l μ → 2 * d ≤ D → D ≤ 1 / 8 →
        IsAdmissibleTime l s →
        eLpNorm (fun h : Height => absoluteMass (weight η d v D l) (maximiser s h 0))
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * referenceCoupling η d v) := by
  obtain ⟨K,hK,habs⟩ := exists_absolute_bound η
  obtain ⟨uE,C,huE,hE⟩ := hE η p hp
  obtain ⟨uI,huI,hI⟩ := Kernel.exists_coupling_identity η
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  refine ⟨min uE uI, C₀ + K * C₀, lt_min huE huI, by positivity, ?_⟩
  intro d v D s l μ hw hl hlt hμ hdD hD hs
  have hweakE : WeakCoupling η uE d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  have hvI := (Kernel.strength_le hw).trans (hw.coupling_le.trans (min_le_right _ _))
  have hdD' : d ≤ D := by linarith [hw.d_pos]
  obtain ⟨hscaled, heq⟩ := Kernel.coupling_at_radius hw hdD' (by linarith)
    (hI hw.v_pos hvI)
  let c := K * referenceCoupling η (d / D) v
  let F (h : Height) := pairing η d v l (maximiser s h 0) (maximiser s h 0)
  let G (h : Height) := pairDensity η l (2 * D) (maximiser s h 0)
  have hc : 0 ≤ c := mul_nonneg hK hscaled.coupling_pos.le
  have h2D : 2 * D ≤ 1 := by linarith
  have hγ := KPZ.one_le_gammaFactor hw h2D
  have hu := hw.coupling_pos.le
  have hΓ : gammaFactor η d v (2 * D) ≤ gammaFactor η d v D := by
    have hD₀ : 0 < D := hw.d_pos.trans_le hdD'
    have hD₂ : d ≤ 2 * D := by linarith [hw.d_pos]
    simp only [gammaFactor, max_eq_left hdD', max_eq_left hD₂]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hD₀ (by linarith)))
      (by positivity)) _
  obtain ⟨hG,hF⟩ := hE d v hweakE l hl hlt μ hμ s hs
  replace hG := hG (2 * D) (by linarith [hw.d_pos]) h2D
  have hF' : eLpNorm F (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₀ * referenceCoupling η d v) :=
    hF.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hu))
  have hG' : eLpNorm (fun h => c * G h) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (K * C₀ * referenceCoupling η d v) := by
    refine (lp_mul_bound (B := C₀ * gammaFactor η d v (2 * D)) hc (hG.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hγ))))).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      c * (C₀ * gammaFactor η d v (2 * D)) ≤ c * (C₀ * gammaFactor η d v D) := by gcongr
      _ = K * C₀ * referenceCoupling η d v := by
        dsimp [c]
        rw [show K * referenceCoupling η (d / D) v * (C₀ * gammaFactor η d v D) =
          K * C₀ * (referenceCoupling η (d / D) v * gammaFactor η d v D) by ring, heq]
  calc
    _ ≤ eLpNorm (F + fun h => c * G h) (ENNReal.ofReal p) μ := by
      have hl₀ := zero_lt_one.trans_le hl
      obtain ⟨κ,hκ,hagree⟩ := Foundations.maximiserMeasurable.2.2.2 s
        (zero_lt_one.trans_le hs.1) l hl₀ hlt 0
      have hW := (continuous_weight (v := v) η hw.d_pos (hw.d_pos.trans_le hdD') hl₀ hlt).measurable
      have hf : Measurable (fun x : Plane × Plane =>
          ENNReal.ofReal ‖weight η d v D l (x.1 - x.2)‖) :=
        (hW.comp (measurable_fst.sub measurable_snd)).norm.ennreal_ofReal
      have hme : Measurable (fun h => ∫⁻ x, ENNReal.ofReal ‖weight η d v D l (x.1 - x.2)‖
          ∂(κ.prod κ) h) := hf.lintegral_kernel
      apply eLpNorm_mono_enorm_ae
      · refine hme.aestronglyMeasurable.congr ?_
        filter_upwards [hμ.2.1] with h hh
        rw [Kernel.prod_apply, hagree h hh.1]
        rfl
      filter_upwards [hμ.2.1] with h hh
      have hA := Energy.probability_maximiser (zero_lt_one.trans_le hl) hlt
        (zero_lt_one.trans_le hs.1) hh.1 0
      refine (habs hw hl hlt hdD hD hscaled.coupling_pos.le _ hA).trans ?_
      rw [Pi.add_apply, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ _ := by
      have hp' : 1 ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hp
      refine (eLpNorm_add_le hp').trans ((add_le_add hF' hG').trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end KPZ.Comparison

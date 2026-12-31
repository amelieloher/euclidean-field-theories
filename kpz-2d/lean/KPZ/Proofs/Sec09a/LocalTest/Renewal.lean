module

public import KPZ.Statements.Window
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp

/-!
# The gap measure between visits in the matching test

The scalar estimates of Step 3 of the proof of Lemma 9.10. The logarithmic estimate
uses the part of the integral with (u \ge d^2/16), corresponding to (r \le 1)
in the substitution (r=d^2/(16u)) of the paper.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace KPZ.LocalTest

/-- The gap measure from the lower heat kernel on the interaction disk at duration one quarter. -/
@[expose] public noncomputable def gapMeasure (d v : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 (1 / 8))).withDensity fun u =>
    ENNReal.ofReal (v / (4 * Real.pi * u) * Real.exp (-(d ^ 2) / (16 * u)))

private theorem integral_cutoff_lower {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    Real.log (2 / d ^ 2) - 1 ≤ ∫ u in (d ^ 2 / 16)..(1 / 8),
      (1 / u) * Real.exp (-(d ^ 2) / (16 * u)) := by
  let a := d ^ 2 / 16
  let b : ℝ := 1 / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a ≤ b := by
    have := pow_le_pow_left₀ hd.le hd₁ 2
    dsimp [a, b]
    linarith
  have h0 : (0 : ℝ) ∉ [[a, b]] := by
    rw [uIcc_of_le hb]
    exact fun h => (not_le_of_gt ha) h.1
  have hpos : ∀ u ∈ [[a, b]], 0 < u := by
    rw [uIcc_of_le hb]
    exact fun _ h => ha.trans_le h.1
  let f := fun u : ℝ => 1 / u - a * u ^ (-2 : ℝ)
  let g := fun u : ℝ => (1 / u) * Real.exp (-(d ^ 2) / (16 * u))
  have hfcont : ContinuousOn f [[a, b]] :=
    (continuousOn_const.div continuousOn_id (fun u hu => (hpos u hu).ne')).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const (fun u hu => Or.inl (hpos u hu).ne')))
  have hgcont : ContinuousOn g [[a, b]] :=
    (continuousOn_const.div continuousOn_id (fun u hu => (hpos u hu).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_id.const_mul _) (fun u hu => by
          exact mul_ne_zero (by norm_num) (hpos u hu).ne')))
  have hle : (∫ u in a..b, f u) ≤ ∫ u in a..b, g u := by
    refine intervalIntegral.integral_mono_on hb hfcont.intervalIntegrable hgcont.intervalIntegrable ?_
    intro u hu
    have hu' := ha.trans_le hu.1
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(d ^ 2) / (16 * u)))
      (one_div_nonneg.mpr hu'.le)
    have hform : f u = 1 / u * (-(d ^ 2) / (16 * u) + 1) := by
      dsimp [f, a]
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu'.le, Real.rpow_two]
      field_simp [hu'.ne']
      ring
    exact hform ▸ he
  have hi (r : ℝ) : IntervalIntegrable (fun u : ℝ => u ^ r) volume a b :=
    (continuousOn_id.rpow_const (fun u hu => Or.inl (hpos u hu).ne') :
      ContinuousOn (fun u : ℝ => u ^ r) [[a, b]]).intervalIntegrable
  have hinvc : ContinuousOn (fun u : ℝ => 1 / u) [[a, b]] :=
    continuousOn_const.div continuousOn_id (fun u hu => (hpos u hu).ne')
  have hinv : IntervalIntegrable (fun u : ℝ => 1 / u) volume a b := hinvc.intervalIntegrable
  have heq : (∫ u in a..b, f u) = Real.log (b / a) - a * (a⁻¹ - b⁻¹) := by
    dsimp [f]
    rw [intervalIntegral.integral_sub hinv ((hi (-2)).const_mul a),
      intervalIntegral.integral_const_mul, integral_one_div h0,
      integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
    norm_num [Real.rpow_neg_one]
    left
    ring
  rw [heq] at hle
  have hab : b / a = 2 / d ^ 2 := by
    dsimp [a, b]
    field_simp
    norm_num
  have hcost : a * (a⁻¹ - b⁻¹) ≤ 1 := by
    rw [mul_sub, mul_inv_cancel₀ ha.ne']
    exact sub_le_self _ (mul_nonneg ha.le (inv_nonneg.mpr (ha.trans_le hb).le))
  exact (by rw [← hab]; linarith : Real.log (2 / d ^ 2) - 1 ≤ _).trans hle

private theorem window_log_lower {Cw d v : ℝ} (hw : TwoSidedWindow Cw d v) :
    1 - (Cw + 1) * v ≤ v / (4 * Real.pi) * (Real.log (2 / d ^ 2) - 1) := by
  have hd := hw.d_pos
  have hv := hw.v_pos
  have h := (abs_le.mp hw.abs_sub_le).2
  have hlog : Real.log (2 / d ^ 2) = Real.log 2 + 2 * Real.log (1 / d) := by
    rw [Real.log_div (by norm_num) (pow_ne_zero _ hd.ne'), Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hπ : 0 < 4 * Real.pi := by positivity
  have hb : -v ≤ v / (4 * Real.pi) * (Real.log 2 - 1) := by
    calc
      -v ≤ -(v / (4 * Real.pi)) := by
        apply neg_le_neg
        apply (div_le_iff₀ hπ).2
        nlinarith [Real.pi_gt_three, mul_nonneg hv.le (show 0 ≤ 4 * Real.pi - 1 by linarith [Real.pi_gt_three])]
      _ = v / (4 * Real.pi) * (-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hv.le hπ.le)
  have hscaled := mul_le_mul_of_nonneg_right h hv.le
  have hev : 1 / v * v = 1 := one_div_mul_cancel hv.ne'
  rw [sub_mul, hev] at hscaled
  have he : (2 * Real.pi)⁻¹ * Real.log (1 / d) * v =
      (v / (4 * Real.pi)) * (2 * Real.log (1 / d)) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at hscaled
  rw [hlog]
  linarith

/-- The gap measure has mass at least (1-(C_w+1)v), as in Step 3 of the proof of Lemma 9.10. -/
public theorem gapMeasure_mass_lower {Cw d v : ℝ} (hw : TwoSidedWindow Cw d v) :
    ENNReal.ofReal (1 - (Cw + 1) * v) ≤ gapMeasure d v univ := by
  let a := d ^ 2 / 16
  let b : ℝ := 1 / 8
  let g := fun u : ℝ => (1 / u) * Real.exp (-(d ^ 2) / (16 * u))
  have ha : 0 < a := by dsimp [a]; positivity [hw.d_pos]
  have hb : a ≤ b := by
    have := pow_le_pow_left₀ hw.d_pos.le hw.d_le_one 2
    dsimp [a, b]
    linarith
  have hg (u : ℝ) (hu : u ∈ Icc a b) : 0 < u := ha.trans_le hu.1
  have hgc : ContinuousOn g [[a,b]] := by
    rw [uIcc_of_le hb]
    exact (continuousOn_const.div continuousOn_id (fun u hu => (hg u hu).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_id.const_mul _) (fun u hu => mul_ne_zero (by norm_num) (hg u hu).ne')))
  have hi : IntegrableOn g (Ioc a b) := (hgc.intervalIntegrable (μ := volume)).1
  have hcoef : 0 ≤ v / (4 * Real.pi) := by positivity [hw.v_pos]
  have hpre :
      ENNReal.ofReal (1 - (Cw + 1) * v) ≤ ENNReal.ofReal (v / (4 * Real.pi) * (∫ u in a..b, g u)) :=
    ENNReal.ofReal_le_ofReal ((window_log_lower hw).trans
      (mul_le_mul_of_nonneg_left (integral_cutoff_lower hw.d_pos hw.d_le_one) hcoef))
  have hW : Measurable g := by dsimp [g]; fun_prop
  rw [intervalIntegral.integral_of_le hb,
    ENNReal.ofReal_mul hcoef, ofReal_integral_eq_lintegral_ofReal hi] at hpre
  · have hW' : Measurable (fun u => ENNReal.ofReal (g u)) := ENNReal.measurable_ofReal.comp hW
    rw [← lintegral_const_mul _ hW'] at hpre
    refine hpre.trans ?_
    rw [gapMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_left ha.le) le_rfl) le_rfl).trans ?_
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) b))]
      with u hu
    rw [← ENNReal.ofReal_mul hcoef]
    dsimp [g]
    ring_nf
    exact le_rfl
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc a b))] with u hu
    exact mul_nonneg (one_div_nonneg.mpr (ha.trans hu.1).le) (Real.exp_pos _).le

/-- The first moment of the gap measure is at most (v/(32π)), the bound in Step 3 of the proof of
Lemma 9.10. -/
public theorem gapMeasure_firstMoment {d v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ u, ENNReal.ofReal u ∂gapMeasure d v) ≤ ENNReal.ofReal (v / (32 * Real.pi)) := by
  have hm : Measurable (fun u : ℝ =>
      ENNReal.ofReal (v / (4 * Real.pi * u) * Real.exp (-(d ^ 2) / (16 * u)))) := by fun_prop
  rw [gapMeasure, lintegral_withDensity_eq_lintegral_mul _ hm ENNReal.measurable_ofReal]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (v / (4 * Real.pi)) ∂volume.restrict (Ioc 0 (1 / 8)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (1 / 8)))]
        with u hu
      have hu₀ : 0 < u := hu.1
      have hp : Real.exp (-(d ^ 2) / (16 * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d))
          (by positivity))
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = v / (4 * Real.pi) * Real.exp (-(d ^ 2) / (16 * u)) := by
          field_simp [Real.pi_ne_zero, hu₀.ne']
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hp
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- For positive cutoff the gap measure is finite, including when its mass exceeds one. -/
public theorem gapMeasure_finite {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) :
    IsFiniteMeasure (gapMeasure d v) := by
  let a := d ^ 2 / 16
  have ha : 0 < a := by dsimp [a]; positivity
  constructor
  rw [gapMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (v / (4 * Real.pi * a)) ∂volume.restrict (Ioc 0 (1 / 8)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (1 / 8)))]
        with u hu
      have huu : 0 < u := hu.1
      have hau : 0 < a / u := div_pos ha huu
      have h₁ : a / u ≤ Real.exp (a / u) := by linarith [Real.add_one_le_exp (a / u)]
      have he : Real.exp (-(d ^ 2) / (16 * u)) ≤ u / a := by
        rw [show -(d ^ 2) / (16 * u) = -(a / u) by dsimp [a]; ring, Real.exp_neg]
        exact (inv_anti₀ hau h₁).trans (by rw [inv_div])
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ v / (4 * Real.pi * u) * (u / a) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by field_simp [Real.pi_ne_zero, huu.ne', ha.ne']
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Reduce the gap measure proportionally when its mass exceeds one. -/
@[expose] public noncomputable def reducedGapMeasure (d v : ℝ) : Measure ℝ :=
  (max 1 (gapMeasure d v univ))⁻¹ • gapMeasure d v

/-- Proportional reduction only decreases the measure. -/
private theorem reducedGapMeasure_le (d v : ℝ) : reducedGapMeasure d v ≤ gapMeasure d v := by
  unfold reducedGapMeasure
  intro S
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left' (ENNReal.inv_le_one.mpr (le_max_left _ _))

/-- The gap law after reduction has mass at most one with the same Step 3 lower bound. -/
public theorem reducedGapMeasure_mass {Cw d v : ℝ} (hCw : 1 ≤ Cw) (hw : TwoSidedWindow Cw d v) :
    ENNReal.ofReal (1 - (Cw + 1) * v) ≤ reducedGapMeasure d v univ ∧
      reducedGapMeasure d v univ ≤ 1 := by
  have := gapMeasure_finite hw.d_pos hw.v_pos.le
  have he : reducedGapMeasure d v univ = min 1 (gapMeasure d v univ) := by
    rw [reducedGapMeasure, Measure.smul_apply, smul_eq_mul]
    rcases le_total (gapMeasure d v univ) 1 with h | h
    · simp only [max_eq_left h, min_eq_right h, inv_one, one_mul]
    · rw [max_eq_right h, min_eq_left h, ENNReal.inv_mul_cancel (by exact ne_of_gt (zero_lt_one.trans_le h))
        (measure_lt_top _ _).ne]
  rw [he]
  refine ⟨le_min ?_ (gapMeasure_mass_lower hw), min_le_left _ _⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [hw.v_pos])

/-- The first moment bound survives proportional reduction. -/
public theorem reducedGapMeasure_firstMoment {d v : ℝ} (hv : 0 ≤ v) :
    (∫⁻ u, ENNReal.ofReal u ∂reducedGapMeasure d v) ≤ ENNReal.ofReal (v / (32 * Real.pi)) :=
  (lintegral_mono' (reducedGapMeasure_le d v) le_rfl).trans (gapMeasure_firstMoment hv)

private theorem productGap_tail {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ univ ≤ 1) (j : ℕ) :
    Measure.pi (fun _ : Fin j => μ) {u | (1 / 8 : ℝ) < ∑ i, u i} ≤
      ENNReal.ofReal (8 * j) * ∫⁻ u, ENNReal.ofReal u ∂μ := by
  let M := Measure.pi (fun _ : Fin j => μ)
  let f := fun u : Fin j → ℝ => ∑ i, ENNReal.ofReal (u i)
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    ENNReal.measurable_ofReal.comp (measurable_pi_apply i)
  have hsubset : {u : Fin j → ℝ | (1 / 8 : ℝ) < ∑ i, u i} ⊆
      {u | ENNReal.ofReal (1 / 8 : ℝ) ≤ f u} := by
    intro u hu
    calc
      _ ≤ ENNReal.ofReal (∑ i, max 0 (u i)) :=
        ENNReal.ofReal_le_ofReal ((le_of_lt hu).trans (Finset.sum_le_sum fun i _ => le_max_right _ _))
      _ = f u := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left _ _)]
        simp only [f, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  have hcoord (i : Fin j) :
      (∫⁻ u : Fin j → ℝ, ENNReal.ofReal (u i) ∂M) ≤ ∫⁻ z, ENNReal.ofReal z ∂μ := by
    rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply i), Measure.pi_map_eval,
      lintegral_smul_measure]
    apply mul_le_of_le_one_left'
    simp only [Finset.prod_const]
    exact pow_le_one₀ zero_le hμ
  have hint : (∫⁻ u, f u ∂M) ≤ (j : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal u ∂μ := by
    dsimp [f]
    have H (i : Fin j) : Measurable (fun u : Fin j → ℝ => ENNReal.ofReal (u i)) :=
      ENNReal.measurable_ofReal.comp (measurable_pi_apply i)
    rw [lintegral_finsetSum _ (fun i _ => H i)]
    exact (Finset.sum_le_sum (fun i _ => hcoord i)).trans_eq (by simp [nsmul_eq_mul])
  calc
    _ ≤ M {u | ENNReal.ofReal (1 / 8 : ℝ) ≤ f u} := measure_mono hsubset
    _ ≤ (∫⁻ u, f u ∂M) / ENNReal.ofReal (1 / 8 : ℝ) :=
      meas_ge_le_lintegral_div hf.aemeasurable
        ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 8)).ne') ENNReal.ofReal_ne_top
    _ ≤ ((j : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal u ∂μ) / ENNReal.ofReal (1 / 8 : ℝ) :=
      ENNReal.div_le_div_right hint _
    _ = _ := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      norm_num [ENNReal.ofReal_mul, mul_assoc, mul_comm, mul_left_comm]

/-- At most (1/4) of the product mass is lost to long total duration, and at least (3/4)
is present before the span restriction. Thus each eligible term keeps at least one half. -/
public theorem reducedGapMeasure_short_span {Cw d v : ℝ} (hCw : 1 ≤ Cw)
    (hw : TwoSidedWindow Cw d v) (j : ℕ) (hj : (j : ℝ) * ((Cw + 1) * v) ≤ 1 / 4) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      Measure.pi (fun _ : Fin j => reducedGapMeasure d v) {u | (∑ i, u i) ≤ 1 / 8} := by
  let μ := reducedGapMeasure d v
  let M := Measure.pi fun _ : Fin j => μ
  let E := {u : Fin j → ℝ | (∑ i, u i) ≤ 1 / 8}
  have hE : MeasurableSet E :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  obtain ⟨hl, hh⟩ := reducedGapMeasure_mass hCw hw
  have hfin : μ univ ≠ ⊤ := ne_of_lt (hh.trans_lt ENNReal.one_lt_top)
  have : IsFiniteMeasure μ := ⟨hfin.lt_top⟩
  have hreal : 1 - (Cw + 1) * v ≤ (μ univ).toReal := by
    have := ENNReal.toReal_mono hfin hl
    exact (le_max_left _ _).trans (by simpa only [ENNReal.toReal_ofReal'] using this)
  have h₀ : (-1 : ℝ) ≤ (μ univ).toReal := (by norm_num : (-1 : ℝ) ≤ 0).trans ENNReal.toReal_nonneg
  have hBern := one_add_mul_sub_le_pow h₀ j
  have htotal : ENNReal.ofReal (3 / 4 : ℝ) ≤ M univ := by
    have hmono := mul_le_mul_of_nonneg_left hreal (show 0 ≤ (j : ℝ) by positivity)
    have hpow : 3 / 4 ≤ (μ univ).toReal ^ j := by linarith
    have := ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_toReal hfin] at this
    simpa only [M, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this
  have hδ := reducedGapMeasure_firstMoment (d := d) hw.v_pos.le
  have hbound : (8 * (j : ℝ)) * (v / (32 * Real.pi)) ≤ 1 / 4 := by
    have hjv : (j : ℝ) * v ≤ 1 / 4 := by
      have hn : 0 ≤ (j : ℝ) * v * Cw := by positivity [hw.v_pos]
      nlinarith
    have hπ : 0 < 32 * Real.pi := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hπ).2
    nlinarith [Real.pi_gt_three]
  have htail : M Eᶜ ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have hid : Eᶜ = {u : Fin j → ℝ | (1 / 8 : ℝ) < ∑ i, u i} := by
      ext u
      simp [E]
    rw [hid]
    refine (productGap_tail hh j).trans (le_trans ?_
      (show ENNReal.ofReal (8 * j) * ENNReal.ofReal (v / (32 * Real.pi)) ≤ ENNReal.ofReal (1 / 4) by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hbound))
    gcongr
  have hs : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) ≤
      M E + ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 2 + 1 / 4 : ℝ) = 3 / 4 by norm_num]
    exact htotal.trans ((measure_add_measure_compl hE).symm.le.trans (add_le_add_right htail _))
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hs

end KPZ.LocalTest

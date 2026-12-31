module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Measure

/-!
# Integrating the distribution bounds

The excess and moment estimates in Steps 1 and 4 of the proof of Proposition 5.10 follow from
layer cake. All power majorants used in the upper tails are integrable.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Energy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem excess_of_tail {f : Ω → ℝ} (hf : Measurable f)
    {α M K : ℝ} (hα : 1 < α) (hM : 0 ≤ M) (hK : 0 < K)
    (htail : ∀ t > 0, P {ω | t < f ω} ≤ ENNReal.ofReal (M / t ^ α)) :
    (∫⁻ ω, ENNReal.ofReal (max (f ω - K) 0) ∂P) ≤
      ENNReal.ofReal (M / (α - 1) * K ^ (1 - α)) := by
  let R (t : ℝ) := M * t ^ (-α)
  have hi : IntegrableOn R (Ioi K) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) hK).const_mul M
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (R t)) :=
    (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
  have hadd := measurePreserving_add_left (volume : Measure ℝ) K
  have hres : MeasurePreserving (fun t => K + t) (volume.restrict (Ioi 0))
      (volume.restrict (Ioi K)) := by
    have H := hadd.restrict_preimage (s := Ioi K) measurableSet_Ioi
    convert H using 2
    ext x
    simp
  have hlayer : (∫⁻ ω, ENNReal.ofReal (max (f ω - K) 0) ∂P) =
      ∫⁻ t in Ioi (0 : ℝ), P {x | t < max (f x - K) 0} :=
    lintegral_eq_lintegral_meas_lt (f := fun ω => max (f ω - K) 0) P
      (ae_of_all _ fun _ => le_max_right _ _) ((hf.sub_const K).max measurable_const).aemeasurable
  rw [hlayer]
  calc
    (∫⁻ t in Ioi (0 : ℝ), P {x | t < max (f x - K) 0}) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (R (K + t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      have he : {x | t < max (f x - K) 0} = {x | K + t < f x} := by
        ext x
        simp only [mem_ofPred_eq, lt_max_iff, not_lt.mpr ht'.le, or_false]
        constructor <;> intro hx <;> linarith
      rw [he]
      simpa only [R, Real.rpow_neg (by linarith : 0 ≤ K + t), div_eq_mul_inv] using
        htail (K + t) (add_pos hK ht')
    _ = ∫⁻ t in Ioi K, ENNReal.ofReal (R t) := hres.lintegral_comp hm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi]
      · congr 1
        dsimp only [R]
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -α < -1) hK]
        rw [show -α + 1 = 1 - α by ring]
        field_simp [show 1 - α ≠ 0 by linarith, show α - 1 ≠ 0 by linarith]
        ring
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := K))] with t ht
        exact mul_nonneg hM (Real.rpow_nonneg (hK.le.trans (le_of_lt ht)) _)

public theorem tail_of_excess {f : Ω → ℝ} (hf : Measurable f)
    {α M K : ℝ} (hK : 0 < K)
    (hexcess : (∫⁻ ω, ENNReal.ofReal (max (f ω - K / 2) 0) ∂P) ≤
      ENNReal.ofReal (M * (K / 2) ^ (1 - α))) :
    P {ω | K < f ω} ≤ ENNReal.ofReal (M * 2 ^ α / K ^ α) := by
  let F (ω : Ω) := ENNReal.ofReal (max (f ω - K / 2) 0)
  have hF : Measurable F := ((hf.sub_const _).max measurable_const).ennreal_ofReal
  have hk : 0 < K / 2 := by positivity
  have hle : P {ω | K < f ω} ≤ P {ω | ENNReal.ofReal (K / 2) ≤ F ω} := by
    apply measure_mono
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (le_max_of_le_left (by
      have : K < f ω := hω
      linarith))
  refine hle.trans ((meas_ge_le_lintegral_div hF.aemeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hk) ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hexcess _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hk]
  congr 1
  rw [Real.rpow_sub hk, Real.rpow_one, Real.div_rpow hK.le (by norm_num : (0:ℝ) ≤ 2)]
  field_simp [Real.rpow_pos_of_pos hK α |>.ne', Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) α |>.ne']

public theorem lp_of_tail [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hn : ∀ ω, 0 ≤ f ω) {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (htail : ∀ t > 0, P {ω | t < f ω} ≤ ENNReal.ofReal (M / t ^ (p + 1))) :
    eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((1 + p * M) ^ p⁻¹) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let g (t : ℝ) := p * t ^ (p - 1)
  have hg (b : ℝ) (_ : 0 < b) : IntervalIntegrable g volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inl (sub_nonneg.mpr hp))).const_mul p
  have hgn : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact mul_nonneg hp₀.le (Real.rpow_nonneg (le_of_lt ht) _)
  have hgint (b : ℝ) : (∫ t in (0 : ℝ)..b, g t) = b ^ p := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      show p - 1 + 1 = p by ring, Real.zero_rpow hp₀.ne', sub_zero]
    field_simp
  have hlayer : (∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P) =
      ∫⁻ t in Ioi 0, P {a | t < f a} * ENNReal.ofReal (g t) := by
    simpa only [hgint] using
      lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hn) hf.aemeasurable hg hgn
  have hsmall : (∫⁻ t in Ioc (0 : ℝ) 1, P {a | t < f a} * ENNReal.ofReal (g t)) ≤ 1 := by
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
        apply lintegral_mono
        intro t
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (prob_le_one (s := {a | t < f a})) bot_le
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((hg 1 one_pos).1)]
        · rw [← intervalIntegral.integral_of_le zero_le_one, hgint, Real.one_rpow, ENNReal.ofReal_one]
        · filter_upwards [ae_restrict_mem (μ := volume)
            (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t ht
          exact mul_nonneg hp₀.le (Real.rpow_nonneg ht.1.le _)
  have hlarge : (∫⁻ t in Ioi (1 : ℝ), P {a | t < f a} * ENNReal.ofReal (g t)) ≤
      ENNReal.ofReal (p * M) := by
    calc
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (p * M * t ^ (-2 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
        have ht₀ : 0 < t := zero_lt_one.trans ht
        refine (mul_le_mul_of_nonneg_right (htail t ht₀) bot_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (div_nonneg hM (Real.rpow_nonneg ht₀.le _))]
        congr 1
        dsimp only [g]
        rw [div_mul_eq_mul_div, mul_left_comm M, ← mul_assoc p M,
          mul_div_assoc, ← Real.rpow_sub ht₀, show p - 1 - (p + 1) = -2 by ring]
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul (p * M))]
        · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos,
            Real.one_rpow]
          norm_num
        · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
          exact mul_nonneg (mul_nonneg hp₀.le hM) (Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  have hs : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ h h' => not_lt_of_ge h.2 h'
  rw [← hs, Measure.restrict_union hd measurableSet_Ioi, lintegral_add_measure] at hlayer
  have hmoment : (∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂P) ≤ ENNReal.ofReal (1 + p * M) := by
    rw [hlayer, ENNReal.ofReal_add zero_le_one (mul_nonneg hp₀.le hM), ENNReal.ofReal_one]
    exact add_le_add hsmall hlarge
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₀)
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀.le,
    one_div, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hp₀.le)]
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp₀.le)
  convert hmoment using 1
  apply lintegral_congr
  intro ω
  rw [Real.enorm_eq_ofReal (hn ω), ENNReal.ofReal_rpow_of_nonneg (hn ω) hp₀.le]

end KPZ.Energy

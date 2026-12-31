module

public import Phi44.Defs.S8a.Symbols
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Four-dimensional radial bounds

The norm here is the maximum of the four coordinate magnitudes. It is
bounded above by the Euclidean norm used in paper line 1731. Radial
integration uses the Haar measure of its unit ball.
-/

open MeasureTheory Set Metric
open scoped ENNReal

namespace Phi44.Proofs.Symbols


/-- Jacobian constant for the radial variable in four dimensions. -/
@[expose] public noncomputable def radialConstant : ℝ :=
  4 * (volume : Measure (Fin 4 → ℝ)).real (ball 0 1)

public theorem radialConstant_nonneg : 0 ≤ radialConstant :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

public theorem momentumBox_subset_ball : momentumBox ⊆ ball (0 : (Fin 4 → ℝ)) 4 := by
  intro q hq
  have hn := (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hq j (Set.mem_univ _))
  exact mem_ball_zero_iff.mpr (hn.trans_lt (by linarith only [Real.pi_lt_d2]))

public theorem norm_sq_le_sum_sq (q : (Fin 4 → ℝ)) : ‖q‖ ^ 2 ≤ ∑ j, q j ^ 2 := by
  let R := ∑ j, q j ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).2 fun j => by
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hR).mpr
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun i => q i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact (pow_le_pow_left₀ (norm_nonneg q) hn 2).trans_eq (Real.sq_sqrt hR)

private theorem radial_integrable (f : ℝ → ℝ)
    (hf : IntegrableOn (fun r : ℝ => r ^ 3 * f r) (Ioo 0 4)) :
    IntegrableOn (fun q : (Fin 4 → ℝ) => f ‖q‖) (ball 0 4) := by
  rw [integrableOn_fun_norm_addHaar]
  simpa only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, show 4 - 1 = 3 by decide] using hf

private theorem radial_integral (f : ℝ → ℝ) :
    ∫ q : (Fin 4 → ℝ) in ball 0 4, f ‖q‖ =
      radialConstant * ∫ r in Ioo (0 : ℝ) 4, r ^ 3 * f r := by
  rw [← integral_indicator measurableSet_ball]
  have he (q : (Fin 4 → ℝ)) : (ball (0 : (Fin 4 → ℝ)) 4).indicator (fun q => f ‖q‖) q =
      (Iio (4 : ℝ)).indicator f ‖q‖ := by
    by_cases h : ‖q‖ < 4
    · simp [Set.indicator_of_mem, h]
    · simp [Set.indicator_of_notMem, h]
  simp_rw [he]
  rw [integral_fun_norm_addHaar]
  simp only [radialConstant, Module.finrank_pi, Fintype.card_fin,
    show 4 - 1 = 3 by decide, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [← mul_assoc]
  apply congrArg (fun y : ℝ => (4 * (volume : Measure (Fin 4 → ℝ)).real (ball 0 1)) * y)
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  by_cases hp : 0 < r <;> by_cases h4 : r < 4 <;> simp [hp, h4]

/-- The majorant after multiplying by the radial Jacobian has a logarithmic primitive. -/
@[expose] public noncomputable def radialMass (t r : ℝ) : ℝ :=
  t / (r ^ 2 * (r ^ 2 + t))

public theorem radialMass_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : 0 ≤ radialMass t r :=
  div_nonneg ht (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) ht))

private theorem radialMass_mul_cube {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    r ^ 3 * radialMass t r = t * (r / (r ^ 2 + t)) := by
  unfold radialMass
  field_simp [hr.ne', show r ^ 2 + t ≠ 0 by positivity]

private theorem radialMass_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (fun r : ℝ => t * (r / (r ^ 2 + t))) :=
  continuous_const.mul (continuous_id.div (by fun_prop) fun _ => by positivity)

public theorem radialMass_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun q : (Fin 4 → ℝ) => radialMass t ‖q‖) (ball 0 4) := by
  apply radial_integrable
  refine ((radialMass_continuous ht).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun r hr => (radialMass_mul_cube ht hr.1).symm) measurableSet_Ioo

private theorem radialMass_integral_ball {t : ℝ} (ht : 0 < t) :
    ∫ q : (Fin 4 → ℝ) in ball 0 4, radialMass t ‖q‖ =
      radialConstant * (t / 2 * Real.log ((16 + t) / t)) := by
  rw [radial_integral]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr => radialMass_mul_cube ht hr.1),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ => t / 2 * Real.log (r ^ 2 + t))
      (t * (r / (r ^ 2 + t))) r := by
    have hc := (((hasDerivAt_id r).fun_pow 2).add_const t).log (show r ^ 2 + t ≠ 0 by positivity)
    convert hc.const_mul (t / 2) using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    ((radialMass_continuous ht).intervalIntegrable _ _)]
  rw [Real.log_div (by positivity : (16 : ℝ) + t ≠ 0) ht.ne']
  norm_num
  ring

public theorem radialMass_integral_le {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫ q : (Fin 4 → ℝ) in momentumBox, radialMass t ‖q‖ ≤
      (3 * radialConstant) * (t * Real.log (2 / t)) := by
  have hmono := setIntegral_mono_set (μ := (volume : Measure (Fin 4 → ℝ))) (radialMass_integrable ht.1)
    (Filter.Eventually.of_forall fun q => radialMass_nonneg ht.1.le ‖q‖)
    momentumBox_subset_ball.eventuallyLE
  rw [radialMass_integral_ball ht.1] at hmono
  have hl : Real.log ((16 + t) / t) ≤ 6 * Real.log (2 / t) := by
    have htwo : 2 ≤ 2 / t := (le_div_iff₀ ht.1).mpr (by linarith only [ht.2])
    have hpow : (2 / t) ^ 5 ≥ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) htwo 5
    have hle : (16 + t) / t ≤ (2 / t) ^ 6 := by
      have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 / t by positivity)
      rw [← pow_succ'] at hh
      refine ((div_le_iff₀ ht.1).mpr ?_).trans hh
      have he : 2 / t * 2 ^ 5 * t = (32 : ℝ) * 2 := by rw [mul_right_comm, div_mul_cancel₀ _ ht.1.ne']; norm_num
      rw [he]
      linarith only [ht.2]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (div_pos (by linarith only [ht.1]) ht.1) hle
  calc
    _ ≤ radialConstant * (t / 2 * Real.log ((16 + t) / t)) := hmono
    _ ≤ radialConstant * (3 * (t * Real.log (2 / t))) := by
      apply mul_le_mul_of_nonneg_left _ radialConstant_nonneg
      linarith only [mul_le_mul_of_nonneg_left hl ht.1.le]
    _ = _ := by ring

end Phi44.Proofs.Symbols

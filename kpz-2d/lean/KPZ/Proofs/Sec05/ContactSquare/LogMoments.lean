module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Logarithmic moments from close-pair probabilities

The incoming estimate in Step 2 of the proof of Proposition 5.13 follows from the tail
integral of the reciprocal of the distance clamped to `[d, 1]`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ContactSquare

private theorem lintegral_tail_rpow :
    (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (t ^ (-(3 / 2) : ℝ))) = 2 := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 1)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun t => t ^ (-(3 / 2) : ℝ)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      Real.rpow_nonneg (zero_le_one.trans ht.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) zero_lt_one]
  norm_num

/-- Uniform moments of the endpoint factor in (5.6) from a small-ball probability bound.
The radial variable may be measured under an annealed law. -/
public theorem gammaFactor_moments_of_small_balls {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {a : Ω → ℝ} (ha : Measurable a)
    {η : Mollifier} {d v : ℝ} (hw : WeakCoupling η (2 * Real.pi) d v)
    {B : ℝ} (hB : 0 ≤ B)
    (hsmall : ∀ h : ℝ, d ≤ h → h ≤ 1 →
      μ {x | a x ≤ h} ≤ ENNReal.ofReal (B * h ^ 2 * gammaFactor η d v h))
    (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal (gammaFactor η d v (min (a x) 1) ^ p) ∂μ) ≤
      ENNReal.ofReal ((p.factorial : ℝ) * Real.exp 1) * (μ univ + 6 * ENNReal.ofReal B) := by
  let R (x : Ω) := (max (min (a x) 1) d)⁻¹
  have hRd (x : Ω) : 0 < max (min (a x) 1) d := hw.d_pos.trans_le (le_max_right _ _)
  have hR (x : Ω) : 1 ≤ R x := by
    exact (one_le_inv₀ (hRd x)).2 (max_le (min_le_right _ _) hw.d_le_one)
  have hpos (x : Ω) : 0 < R x := zero_lt_one.trans_le (hR x)
  have hfac : 0 ≤ referenceCoupling η d v / (2 * Real.pi) :=
    div_nonneg hw.coupling_pos.le (by positivity)
  have hfac' : referenceCoupling η d v / (2 * Real.pi) ≤ 1 :=
    (div_le_one₀ (by positivity)).2 hw.coupling_le
  have hgamma (x : Ω) : gammaFactor η d v (min (a x) 1) ≤ 1 + Real.log (R x) := by
    unfold gammaFactor
    rw [one_div]
    exact add_le_add_right (mul_le_of_le_one_left (Real.log_nonneg (hR x)) hfac') _
  have hgamma₀ (x : Ω) : 0 ≤ gammaFactor η d v (min (a x) 1) :=
    by simpa only [gammaFactor, one_div, R] using
      add_nonneg zero_le_one (mul_nonneg hfac (Real.log_nonneg (hR x)))
  have ht (t : ℝ) (ht : 1 < t) :
      μ {x | t ≤ R x} ≤ ENNReal.ofReal (3 * B) * ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) := by
    have ht₀ := zero_lt_one.trans ht
    have ht₁ : t⁻¹ < 1 := (inv_lt_one₀ ht₀).2 ht
    have hset : {x | t ≤ R x} ⊆ {x | a x ≤ t⁻¹} := by
      intro x hx
      have hh := (le_inv_comm₀ ht₀ (hRd x)).1 hx
      exact (min_le_iff.mp ((le_max_left _ _).trans hh)).resolve_right ht₁.not_ge
    by_cases hdt : d ≤ t⁻¹
    · have hγ : gammaFactor η d v t⁻¹ ≤ 3 * t ^ (1 / 2 : ℝ) := by
        unfold gammaFactor
        rw [max_eq_left hdt, one_div, inv_inv]
        have hlog := Real.log_le_rpow_div ht₀.le (by norm_num : (0 : ℝ) < 1 / 2)
        have hlog₀ := Real.log_nonneg ht.le
        have hpow : 1 ≤ t ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow ht.le (by norm_num)
        linarith [mul_le_of_le_one_left hlog₀ hfac']
      apply (measure_mono hset).trans ((hsmall _ hdt ht₁.le).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 3 * B)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ B * (t⁻¹) ^ 2 * (3 * t ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hγ (by positivity)
        _ = _ := by
          rw [inv_pow, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht₀.le,
            show (-(3 / 2) : ℝ) = -(2 : ℝ) + 1 / 2 by norm_num,
            Real.rpow_add ht₀]
          ring_nf
    · have hempty : {x | t ≤ R x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        have hh := (le_inv_comm₀ ht₀ (hRd x)).1 hx
        exact hdt ((le_max_right _ _).trans hh)
      rw [hempty, measure_empty]
      exact zero_le
  have hRi : (∫⁻ x, ENNReal.ofReal (R x) ∂μ) ≤ μ univ + 6 * ENNReal.ofReal B := by
    have hmeas : Measurable R := ((ha.min measurable_const).max measurable_const).inv
    rw [lintegral_eq_lintegral_meas_le μ (ae_of_all _ fun x => (hpos x).le) hmeas.aemeasurable]
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    apply add_le_add
    · calc
        _ ≤ ∫⁻ _t : ℝ in Ioc 0 1, μ univ := lintegral_mono fun _ => measure_mono (subset_univ _)
        _ = _ := by simp [Real.volume_Ioc]
    · calc
        _ ≤ ∫⁻ t in Ioi 1, ENNReal.ofReal (3 * B) * ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ ht))
        _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_tail_rpow,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
          ring
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((p.factorial : ℝ) * Real.exp 1) * ENNReal.ofReal (R x) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      apply (pow_le_pow_left₀ (hgamma₀ x) (hgamma x) _).trans
      have hh := Real.pow_div_factorial_le_exp (1 + Real.log (R x)) (add_nonneg zero_le_one (Real.log_nonneg (hR x))) p
      rw [Real.exp_add, Real.exp_log (hpos x)] at hh
      simpa only [mul_assoc, mul_comm (p.factorial : ℝ) (Real.exp 1 * R x)] using
        (div_le_iff₀ (by exact_mod_cast p.factorial_pos)).1 hh
    _ ≤ _ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      gcongr

/-- The normalized kernel factor at time radius `r` is bounded by the endpoint
factor at unit radius, as in Step 2 of the proof of Proposition 5.13. -/
public theorem gammaFactor_ratio_le {η : Mollifier} {u₀ d v : ℝ}
    (hw : WeakCoupling η u₀ d v) {r b : ℝ} (hr : r ≤ 1) :
    gammaFactor η d v (min b r) / gammaFactor η d v r ≤ gammaFactor η d v (min b 1) := by
  have hg := KPZ.one_le_gammaFactor hw hr
  have hp := zero_lt_one.trans_le hg
  by_cases hb : r ≤ b
  · rw [min_eq_right hb, div_self hp.ne']
    exact KPZ.one_le_gammaFactor hw (min_le_right _ _)
  · have hb' := le_of_not_ge hb
    rw [min_eq_left hb', min_eq_left (hb'.trans hr)]
    apply div_le_self ((zero_le_one).trans (KPZ.one_le_gammaFactor hw (hb'.trans hr))) hg

end KPZ.ContactSquare

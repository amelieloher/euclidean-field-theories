module

public import Phi44Eps.Proofs.S10.Evolution.NormBound
import Phi44Eps.Proofs.S10.Evolution.Gronwall
import Phi44Eps.Proofs.S10.Evolution.Dilation
import Phi44Eps.Proofs.S10.Calculus.Norms
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound for the dilated measures (paper, line 3614)

Gronwall's inequality for the norms of the dilated measures. The jumps contribute the factor `exp (2 m M ∫ dr/R) ≤ exp (2 m M)`, so the constant is independent of the lengths.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

/-- The norm of a dilated family of bounded norm `‖·‖₁` is bounded. -/
private theorem exists_norm_bound (hm : 1 ≤ m) {A R : ℝ} {p : ℝ → ℝ} {ν : ℝ → SignedMeasure (Fin m → Space)} (hν : IsWeakFamily ν A)
    (hp : ∀ r, 0 < p r / R) (hp1 : ∀ r, p r / R ≤ 1) : ∃ D : ℝ, ∀ r, configNorm (dilated p R ν r) ≤ ENNReal.ofReal D := by
  obtain ⟨C, hC⟩ := kernelDilation m hm
  obtain ⟨C', hC'⟩ := kernelCalculusNorms m hm
  refine ⟨max C 0 * (max C' 0 * A), fun r => ((hC (ν r) _ (hp r) (hp1 r)).1).trans ?_⟩
  rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_mul (le_max_right _ _)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) ((hC' (ν r)).2.trans ?_)
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (hν.bound r)

private theorem intervalIntegrable_toReal {N : ℝ → ℝ≥0∞} (hN : Measurable N) {D : ℝ} (hD : ∀ r, N r ≤ ENNReal.ofReal D) (x y : ℝ) :
    IntervalIntegrable (fun r => (N r).toReal) volume x y := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := max D 0) measure_Ioc_lt_top.ne hN.ennreal_toReal.aestronglyMeasurable (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hD r)).trans_eq ENNReal.toReal_ofReal'

/-- The extended form of an integral of a nonnegative function. -/
private theorem ofReal_integral_le {g : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (hg : ∀ r ∈ Ioc x y, 0 ≤ g r) :
    ENNReal.ofReal (∫ r in x..y, g r) ≤ ∫⁻ r in Ioc x y, ENNReal.ofReal (g r) := by
  rw [intervalIntegral.integral_of_le hxy]
  refine (Real.ofReal_le_enorm _).trans ((enorm_integral_le_lintegral_enorm _).trans_eq ?_)
  exact setLIntegral_congr_fun measurableSet_Ioc fun r hr => Real.enorm_of_nonneg (hg r hr)

namespace IsFlow

variable {M A R₀ R : ℝ} {p j b : ℝ → ℝ} {Q : ℝ → Measure Space} {μ f : ℝ → SignedMeasure (Fin m → Space)}

/-- The rate of growth by the jumps. -/
private def jumpRate (m : ℕ) (M R : ℝ) (p j : ℝ → ℝ) (r : ℝ) : ℝ := j r * m * (1 + p r / R * max M 0) / p r

private theorem continuous_jumpRate (h : IsFlow M A R₀ R p j b Q μ f) : Continuous (jumpRate m M R p j) :=
  ((h.j_continuous.mul continuous_const).mul (continuous_const.add ((h.p_continuous.div_const R).mul continuous_const))).div h.p_continuous fun r => (h.p_pos r).ne'

private theorem jumpRate_nonneg (h : IsFlow M A R₀ R p j b Q μ f) (r : ℝ) : 0 ≤ jumpRate m M R p j r :=
  div_nonneg (mul_nonneg (mul_nonneg (h.j_nonneg r) m.cast_nonneg) (add_nonneg zero_le_one (mul_nonneg (h.ratio_nonneg r) (le_max_right _ _)))) (h.p_pos r).le

/-- The integral inequality in real numbers. -/
private theorem real_mild (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {D : ℝ} (hD : ∀ r, configNorm (dilated p R μ r) ≤ ENNReal.ofReal D)
    (hE : ∀ r, configNorm (dilated p R f r) ≤ ENNReal.ofReal D) {x : ℝ} (hx : x ∈ Icc R₀ R) :
    (configNorm (dilated p R μ x)).toReal ≤ Real.exp (flowExponent m R₀ p j b x) * (configNorm (dilated p R μ R₀)).toReal +
      ∫ r in R₀..x, Real.exp (flowExponent m R₀ p j b x - flowExponent m R₀ p j b r) *
        (jumpRate m M R p j r * (configNorm (dilated p R μ r)).toReal + (configNorm (dilated p R f r)).toReal / p r) := by
  have h0 := h.norm_mild hm hx
  have hNi := intervalIntegrable_toReal (h.measurable_norm hm h.weak) hD R₀ x
  have hFi := intervalIntegrable_toReal (h.measurable_norm hm h.forcing) hE R₀ x
  have hNt (r : ℝ) : ENNReal.ofReal (configNorm (dilated p R μ r)).toReal = configNorm (dilated p R μ r) := ENNReal.ofReal_toReal ((hD r).trans_lt ENNReal.ofReal_lt_top).ne
  have hFt (r : ℝ) : ENNReal.ofReal (configNorm (dilated p R f r)).toReal = configNorm (dilated p R f r) := ENNReal.ofReal_toReal ((hE r).trans_lt ENNReal.ofReal_lt_top).ne
  generalize hN : (fun r => configNorm (dilated p R μ r)) = N at *
  generalize hF : (fun r => configNorm (dilated p R f r)) = Φ at *
  have hN' (r : ℝ) : configNorm (dilated p R μ r) = N r := congrFun hN r
  have hF' (r : ℝ) : configNorm (dilated p R f r) = Φ r := congrFun hF r
  simp only [hN', hF'] at *
  set β := flowExponent m R₀ p j b with hβ
  have hβc : Continuous β := h.continuous_exponent
  have hpc : Continuous fun r => (p r)⁻¹ := h.p_continuous.inv₀ fun r => (h.p_pos r).ne'
  let g : ℝ → ℝ := fun r => Real.exp (-β r) * (jumpRate m M R p j r * (N r).toReal + (p r)⁻¹ * (Φ r).toReal)
  have hg0 (r : ℝ) : 0 ≤ g r :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (h.jumpRate_nonneg r) ENNReal.toReal_nonneg) (mul_nonneg (inv_nonneg.2 (h.p_pos r).le) ENNReal.toReal_nonneg))
  have hgi : IntervalIntegrable g volume R₀ x :=
    ((hNi.continuousOn_mul h.continuous_jumpRate.continuousOn).add (hFi.continuousOn_mul hpc.continuousOn)).continuousOn_mul (Real.continuous_exp.comp hβc.neg).continuousOn
  have e1 (r : ℝ) : ENNReal.ofReal (Real.exp (-β r) / p r) * (ENNReal.ofReal (j r) * (m * (ENNReal.ofReal (1 + p r / R * max M 0) * N r)) + Φ r) = ENNReal.ofReal (g r) := by
    have hj := h.j_nonneg r
    have h1 : 0 ≤ 1 + p r / R * max M 0 := add_nonneg zero_le_one (mul_nonneg (h.ratio_nonneg r) (le_max_right _ _))
    rw [← hNt r, ← hFt r, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul m.cast_nonneg, ← ENNReal.ofReal_mul hj,
      ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le (h.p_pos r).le)]
    simp only [g, jumpRate]
    congr 1
    ring
  simp only [e1] at h0
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).1 hgi) (Filter.Eventually.of_forall hg0), ← hNt R₀,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (integral_nonneg hg0), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← intervalIntegral.integral_of_le hx.1] at h0
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (add_nonneg ENNReal.toReal_nonneg (intervalIntegral.integral_nonneg hx.1 fun r _ => hg0 r))), mul_add,
    ← intervalIntegral.integral_const_mul] at h2
  refine h2.trans_eq (congrArg _ (intervalIntegral.integral_congr fun r _ => ?_))
  simp only [g, sub_eq_add_neg, Real.exp_add, div_eq_inv_mul, mul_assoc]

/-- The exponent of the growth between the lengths `r` and `R`. -/
private theorem exp_growth_le (h : IsFlow M A R₀ R p j b Q μ f) {B : ℝ} (hB : ∀ r, b r ≤ B) {r : ℝ} (hr : r ∈ Icc R₀ R) :
    Real.exp (flowExponent m R₀ p j b R - flowExponent m R₀ p j b r + ∫ t in r..R, jumpRate m M R p j t) ≤ Real.exp (2 * m * max M 0) * (R / r) ^ B := by
  have hr0 : 0 < r := h.pos.trans_le hr.1
  have hR := h.R_pos
  have hc : Continuous fun t => (b t - m * j t) / p t := (h.b_continuous.sub (continuous_const.mul h.j_continuous)).div h.p_continuous fun r => (h.p_pos r).ne'
  have hM : 0 ≤ max M 0 := le_max_right _ _
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume r R := by
    refine (ContinuousOn.inv₀ continuousOn_id fun t ht => ?_).intervalIntegrable
    rw [uIcc_of_le hr.2] at ht
    exact (hr0.trans_le ht.1).ne'
  have h1 : flowExponent m R₀ p j b R - flowExponent m R₀ p j b r + ∫ t in r..R, jumpRate m M R p j t ≤ B * Real.log (R / r) + 2 * m * max M 0 := by
    have e : flowExponent m R₀ p j b R - flowExponent m R₀ p j b r = ∫ t in r..R, (b t - m * j t) / p t :=
      intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    rw [e, ← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (h.continuous_jumpRate.intervalIntegrable _ _)]
    have h2 : ∫ t in r..R, ((b t - m * j t) / p t + jumpRate m M R p j t) ≤ ∫ t in r..R, (B * t⁻¹ + 2 * m * max M 0 / R) := by
      refine intervalIntegral.integral_mono_on hr.2 ((hc.add h.continuous_jumpRate).intervalIntegrable _ _) ((hinv.const_mul B).add intervalIntegrable_const) fun t ht => ?_
      have ht0 : 0 < t := hr0.trans_le ht.1
      have ept : p t = t := h.p_eq t ⟨hr.1.trans ht.1, ht.2⟩
      have e3 : (b t - m * j t) / p t + jumpRate m M R p j t = b t * t⁻¹ + j t * m * max M 0 / R := by
        rw [jumpRate, ept]
        field_simp
        ring
      rw [e3]
      refine add_le_add (mul_le_mul_of_nonneg_right (hB t) (inv_nonneg.2 ht0.le)) (div_le_div_of_nonneg_right ?_ hR.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.j_le t) m.cast_nonneg) hM
    refine h2.trans ?_
    rw [intervalIntegral.integral_add (hinv.const_mul B) intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_inv_of_pos hr0 hR, intervalIntegral.integral_const, smul_eq_mul]
    refine add_le_add_right ?_ _
    have h3 : (R - r) * (2 * m * max M 0 / R) = (R - r) / R * (2 * m * max M 0) := by ring
    rw [h3]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one hR).2 (by linarith only [hr0]))
  refine (Real.exp_le_exp.2 h1).trans_eq ?_
  rw [Real.exp_add, Real.rpow_def_of_pos (div_pos hR hr0), mul_comm B, mul_comm]

/-- **The bound for the dilated measures**, with a constant that depends only on `m` and `M`. -/
public theorem gap (hm : 1 ≤ m) (h : IsFlow M A R₀ R p j b Q μ f) {B : ℝ} (hB : ∀ r, b r ≤ B) :
    configNorm (dilated p R μ R) ≤ ENNReal.ofReal (Real.exp (2 * m * max M 0)) *
      (ENNReal.ofReal ((R / R₀) ^ B) * configNorm (dilated p R μ R₀) + ∫⁻ r in Ioc R₀ R, ENNReal.ofReal ((R / r) ^ B / r) * configNorm (dilated p R f r)) := by
  obtain ⟨D₁, hD₁⟩ := exists_norm_bound hm h.weak (fun r => div_pos (h.p_pos r) h.R_pos) h.ratio_le_one
  obtain ⟨D₂, hD₂⟩ := exists_norm_bound hm h.forcing (fun r => div_pos (h.p_pos r) h.R_pos) h.ratio_le_one
  have hD (r : ℝ) : configNorm (dilated p R μ r) ≤ ENNReal.ofReal (max D₁ D₂) := (hD₁ r).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hE (r : ℝ) : configNorm (dilated p R f r) ≤ ENNReal.ofReal (max D₁ D₂) := (hD₂ r).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hpc : Continuous fun r => (p r)⁻¹ := h.p_continuous.inv₀ fun r => (h.p_pos r).ne'
  have hφ : IntervalIntegrable (fun r => (configNorm (dilated p R f r)).toReal / p r) volume R₀ R := by
    simp only [div_eq_inv_mul]
    exact (intervalIntegrable_toReal (h.measurable_norm hm h.forcing) hE R₀ R).continuousOn_mul hpc.continuousOn
  have h1 := gronwall_integral h.le h.continuous_jumpRate h.jumpRate_nonneg h.continuous_exponent (intervalIntegrable_toReal (h.measurable_norm hm h.weak) hD R₀ R) hφ
    fun x hx => h.real_mild hm hD hE hx
  have hNt (r : ℝ) : ENNReal.ofReal (configNorm (dilated p R μ r)).toReal = configNorm (dilated p R μ r) := ENNReal.ofReal_toReal ((hD r).trans_lt ENNReal.ofReal_lt_top).ne
  have hFt (r : ℝ) : ENNReal.ofReal (configNorm (dilated p R f r)).toReal = configNorm (dilated p R f r) := ENNReal.ofReal_toReal ((hE r).trans_lt ENNReal.ofReal_lt_top).ne
  have hE0 : 0 ≤ Real.exp (2 * m * max M 0) := (Real.exp_pos _).le
  have hz : flowExponent m R₀ p j b R₀ = 0 := intervalIntegral.integral_same
  rw [← hNt R]
  refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hNt, ← mul_assoc, ← ENNReal.ofReal_mul hE0]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    simpa only [hz, sub_zero] using h.exp_growth_le hB (left_mem_Icc.2 h.le)
  · refine (ofReal_integral_le h.le fun r _ => mul_nonneg (Real.exp_pos _).le (div_nonneg ENNReal.toReal_nonneg (h.p_pos r).le)).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have hr' : r ∈ Icc R₀ R := ⟨hr.1.le, hr.2⟩
    have hr0 : 0 < r := h.pos.trans hr.1
    have h3 : 0 ≤ (R / r) ^ B / r := div_nonneg (Real.rpow_nonneg (div_nonneg h.R_pos.le hr0.le) _) hr0.le
    rw [← hFt r, ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_mul hE0, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, h.p_eq r hr']
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (h.exp_growth_le hB hr') (div_nonneg ENNReal.toReal_nonneg hr0.le)).trans_eq ?_)
    ring

end IsFlow

end Phi44Eps.Proofs.KernelEvolution

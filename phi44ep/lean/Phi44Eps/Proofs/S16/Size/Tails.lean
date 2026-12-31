module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Moments from Gaussian tails and from exponential moments

Used in the proof of Lemma 16.2 (paper `paper/phi44eps.tex`, lines 6103–6119).

* `integral_rpow_of_tail`: a random variable `Y ≥ 0` with `P(Y > t) ≤ D e^{-t²/D}` has `E[(1+Y)^m] ≤ C(D,m)`.
* `exists_eLpNorm_of_exp`: if `E[e^{tX}] ≤ e^{t²V/2}` for all `t`, then the norm of `X` in `L^m` is at most `C_m V^{1/2}`, also for `V = 0`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.NaturalSize

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Gaussian tails -/

private theorem summable_tail {D : ℝ} (hD : 0 < D) (k : ℕ) : Summable fun n : ℕ => ((n : ℝ) + 2) ^ k * (D * Real.exp (-((n : ℝ) ^ 2 / D))) := by
  have h1 := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul k (inv_pos.2 hD))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.mul_left (D * Real.exp (3 * D⁻¹)))
  have h2 : Real.exp (-((n : ℝ) ^ 2 / D)) ≤ Real.exp (3 * D⁻¹) * Real.exp (-D⁻¹ * ((n + 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_add, Real.exp_le_exp, div_eq_mul_inv]
    push_cast
    have h3 : (n : ℝ) ≤ n ^ 2 + 1 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (inv_pos.2 hD).le]
  calc ((n : ℝ) + 2) ^ k * (D * Real.exp (-((n : ℝ) ^ 2 / D)))
      ≤ ((n : ℝ) + 2) ^ k * (D * (Real.exp (3 * D⁻¹) * Real.exp (-D⁻¹ * ((n + 2 : ℕ) : ℝ)))) := by gcongr
    _ = _ := by push_cast; ring

/-- The constant of `integral_rpow_of_tail`. -/
@[expose] noncomputable def tailMoment (D m : ℝ) : ℝ := 1 + ∑' n : ℕ, ((n : ℝ) + 2) ^ ⌈m⌉₊ * (D * Real.exp (-((n : ℝ) ^ 2 / D)))

theorem one_le_tailMoment {D : ℝ} (hD : 0 < D) (m : ℝ) : 1 ≤ tailMoment D m :=
  le_add_of_nonneg_right (tsum_nonneg fun n => by positivity)

/-- The moments of a variable with a Gaussian tail. -/
theorem integral_rpow_of_tail [IsProbabilityMeasure P] {D : ℝ} (hD : 0 < D) {Y : Ω → ℝ} (hY : Measurable Y) (h0 : ∀ ω, 0 ≤ Y ω)
    (ht : ∀ t : ℝ, 0 ≤ t → P.real {ω | t < Y ω} ≤ D * Real.exp (-(t ^ 2 / D))) (m : ℝ) :
    Integrable (fun ω => (1 + Y ω) ^ m) P ∧ ∫ ω, (1 + Y ω) ^ m ∂P ≤ tailMoment D m := by
  set k := ⌈m⌉₊ with hk
  have hs := summable_tail hD k
  have hmeas : Measurable fun ω => (1 + Y ω) ^ m := (hY.const_add 1).pow_const m
  have hset (n : ℕ) : MeasurableSet {ω | (n : ℝ) < Y ω} := measurableSet_lt measurable_const hY
  have hpt (ω : Ω) : ENNReal.ofReal ((1 + Y ω) ^ m) ≤ 1 + ∑' n : ℕ, ({ω | (n : ℝ) < Y ω}.indicator (fun _ => ENNReal.ofReal (((n : ℝ) + 2) ^ k)) ω) := by
    have h1 : 1 ≤ 1 + Y ω := by linarith [h0 ω]
    have h2 : (1 + Y ω) ^ m ≤ (1 + Y ω) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil m)
    rcases (h0 ω).eq_or_lt with h3 | h3
    · refine le_add_right (ENNReal.ofReal_le_one.2 (h2.trans_eq ?_))
      rw [← h3, add_zero, one_pow]
    · refine le_add_left (le_trans ?_ (ENNReal.le_tsum (⌈Y ω⌉₊ - 1)))
      have h4 : 0 < ⌈Y ω⌉₊ := Nat.ceil_pos.2 h3
      have h5 : ((⌈Y ω⌉₊ - 1 : ℕ) : ℝ) < Y ω := Nat.lt_ceil.1 (Nat.sub_lt h4 one_pos)
      have h6 : Y ω ≤ ((⌈Y ω⌉₊ - 1 : ℕ) : ℝ) + 1 := by
        have h7 := Nat.le_ceil (Y ω)
        rwa [← Nat.sub_add_cancel h4, Nat.cast_add, Nat.cast_one] at h7
      rw [Set.indicator_of_mem (by exact h5)]
      refine ENNReal.ofReal_le_ofReal (h2.trans (pow_le_pow_left₀ (by linarith) (by linarith) k))
  have hint : ∫⁻ ω, ENNReal.ofReal ((1 + Y ω) ^ m) ∂P ≤ ENNReal.ofReal (tailMoment D m) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_tsum fun n => ((measurable_const.indicator (hset n))).aemeasurable, tailMoment,
      ENNReal.ofReal_add zero_le_one (tsum_nonneg fun n => by positivity), ENNReal.ofReal_one, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
    rw [lintegral_indicator_const (hset n), ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (ht n n.cast_nonneg)
  have hnn (ω : Ω) : 0 ≤ (1 + Y ω) ^ m := Real.rpow_nonneg (by linarith [h0 ω]) _
  have hC : 0 ≤ tailMoment D m := zero_le_one.trans (one_le_tailMoment hD m)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable (ae_of_all _ hnn)).1 (hint.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC hint

/-! ### Exponential moments -/

private theorem abs_rpow_le (y : ℝ) {m : ℝ} (hm : 0 ≤ m) : |y| ^ m ≤ (⌈m⌉₊.factorial * Real.exp 1) * (Real.exp y + Real.exp (-y)) := by
  have h1 : |y| ^ m ≤ (1 + |y|) ^ ⌈m⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (abs_nonneg y) (by linarith) hm).trans (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil m))
  have h2 := Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) ⌈m⌉₊
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h2
  have h3 : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
    rcases abs_cases y with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith [Real.exp_pos y, Real.exp_pos (-y)]
  have h4 : 0 ≤ (⌈m⌉₊.factorial * Real.exp 1 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- The constant of `eLpNorm_le_of_exp`. -/
@[expose] noncomputable def expMoment (m : ℝ) : ℝ := ⌈m⌉₊.factorial * Real.exp 1 * (2 * Real.exp (1 / 2))

theorem one_le_expMoment (m : ℝ) : 1 ≤ expMoment m := by
  have h1 : (1 : ℝ) ≤ ⌈m⌉₊.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  have h4 : 1 ≤ ⌈m⌉₊.factorial * Real.exp 1 := one_le_mul_of_one_le_of_one_le h1 h2
  exact one_le_mul_of_one_le_of_one_le h4 (by linarith)

private theorem eLpNorm_le_of_pos {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) {s m : ℝ} (hs : 0 < s) (hm : 1 ≤ m)
    (h : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P ∧ ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (t ^ 2 * s ^ 2 / 2)) :
    eLpNorm X (.ofReal m) P ≤ .ofReal (expMoment m * s) := by
  have hm0 : 0 < m := by linarith
  have hK := one_le_expMoment m
  have h1 := h s⁻¹
  have h2 := h (-s⁻¹)
  have e1 : s⁻¹ ^ 2 * s ^ 2 / 2 = 1 / 2 := by field_simp
  have e2 : (-s⁻¹) ^ 2 * s ^ 2 / 2 = 1 / 2 := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  have hpt (ω : Ω) : ‖X ω‖ₑ ^ m ≤ ENNReal.ofReal (s ^ m * (⌈m⌉₊.factorial * Real.exp 1 * (Real.exp (s⁻¹ * X ω) + Real.exp (-s⁻¹ * X ω)))) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hm0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := mul_le_mul_of_nonneg_left (abs_rpow_le (s⁻¹ * X ω) hm0.le) (Real.rpow_nonneg hs.le m)
    rw [← Real.mul_rpow hs.le (abs_nonneg _), abs_mul, abs_of_pos (inv_pos.2 hs), mul_inv_cancel_left₀ hs.ne', ← neg_mul] at h3
    exact h3
  have hi : Integrable (fun ω => s ^ m * (⌈m⌉₊.factorial * Real.exp 1 * (Real.exp (s⁻¹ * X ω) + Real.exp (-s⁻¹ * X ω)))) P :=
    ((h1.1.add h2.1).const_mul (⌈m⌉₊.factorial * Real.exp 1)).const_mul (s ^ m)
  have hint : ∫⁻ ω, ‖X ω‖ₑ ^ m ∂P ≤ ENNReal.ofReal (s ^ m * expMoment m) := by
    refine (lintegral_mono hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_const_mul]
    rw [integral_add h1.1 h2.1, expMoment]
    have h3 := add_le_add h1.2 h2.2
    rw [← two_mul] at h3
    gcongr
  have hp0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hm0.le]
  refine (ENNReal.rpow_le_rpow hint (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul hs.le, mul_one_div_cancel hm0.ne', Real.rpow_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  refine (Real.rpow_le_rpow_of_exponent_le hK ((div_le_one hm0).2 hm)).trans_eq (Real.rpow_one _)

/-- **The norm in `L^m` of a sub-Gaussian variable**, also for `V = 0`. -/
theorem eLpNorm_le_of_exp {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) {V m : ℝ} (hV : 0 ≤ V) (hm : 1 ≤ m)
    (h : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) P ∧ ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (t ^ 2 * V / 2)) :
    eLpNorm X (.ofReal m) P ≤ .ofReal (expMoment m * √V) := by
  have h1 : Tendsto (fun s : ℝ => ENNReal.ofReal (expMoment m * s)) (𝓝[>] √V) (𝓝 (ENNReal.ofReal (expMoment m * √V))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := (Real.sqrt_nonneg V).trans_lt hs
  refine eLpNorm_le_of_pos hX hs0 hm fun t => ⟨(h t).1, (h t).2.trans (Real.exp_le_exp.2 ?_)⟩
  have h2 : V ≤ s ^ 2 := by
    rw [← Real.sq_sqrt hV]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg V) (le_of_lt hs) 2
  have := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
  linarith

end Phi44Eps.Proofs.NaturalSize

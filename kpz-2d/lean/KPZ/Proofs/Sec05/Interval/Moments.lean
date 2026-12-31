module

public import KPZ.Proofs.Sec05.Interval.DriftBound
public import KPZ.Proofs.Sec05.Interval.Stationarity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp

/-!
# Moment bounds for the common drift envelope

The powers of the height weight and the product estimate implement the use
of Hölder's inequality in Step 4 of the proof of Proposition 5.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {p : ℝ}

public theorem eLpNorm_real_eq {E : Type*} [TopologicalSpace E] [ENorm E]
    {f : A → E} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ = eLpNorm' f p μ := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]

public theorem ennNorm_mono {F G : A → ℝ≥0∞} (hp : 0 < p)
    (h : ∀ᵐ a ∂μ, F a ≤ G a) : eLpNorm' F p μ ≤ eLpNorm' G p μ := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae
    (h.mono fun _ ha => ENNReal.rpow_le_rpow ha hp.le)) (by positivity)

public theorem ennNorm_const_mul {F : A → ℝ≥0∞} (hp : 0 < p) (hF : Measurable F) (C : ℝ≥0∞) :
    eLpNorm' (fun a => C * F a) p μ = C * eLpNorm' F p μ := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hm : Measurable (fun a => F a ^ p) := ENNReal.continuous_rpow_const.measurable.comp hF
  rw [lintegral_const_mul _ hm,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show p * (1/p) = 1 by field_simp, ENNReal.rpow_one]

public theorem ennNorm_mul {F G : A → ℝ≥0∞} (hp : 0 < p)
    (hF : Measurable F) (hG : Measurable G) :
    eLpNorm' (fun a => F a * G a) p μ ≤ eLpNorm' F (2*p) μ * eLpNorm' G (2*p) μ := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  exact ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp (by linarith)
    (by field_simp; ring) μ hF.aemeasurable hG.aemeasurable

public theorem ennNorm_sum {ι : Type*} (hp : 1 ≤ p) (s : Finset ι) (F : ι → A → ℝ≥0∞)
    (hF : ∀ i ∈ s, Measurable (F i)) :
    eLpNorm' (fun a => ∑ i ∈ s, F i a) p μ ≤ ∑ i ∈ s, eLpNorm' (F i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [eLpNorm'_eq_lintegral_enorm, show 0 < p by linarith]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hm : Measurable (fun a => ∑ j ∈ s, F j a) :=
      Finset.measurable_sum _ fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact (eLpNorm'_add_le (hF i (Finset.mem_insert_self _ _)).aestronglyMeasurable
      hm.aestronglyMeasurable hp).trans
        (add_le_add_right (ih fun j hj => hF j (Finset.mem_insert_of_mem hj)) _)

private theorem ennNorm_pow (F : A → ℝ≥0∞) (hp : 0 < p) {k : ℕ} (hk : k ≠ 0) :
    eLpNorm' (fun a => F a ^ k) p μ = eLpNorm' F (p*k) μ ^ k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  rw [mul_comm (k : ℝ) p, show 1 / (p*k) * k = 1/p by field_simp]

private theorem coefficient_le_power {a k : ℕ} (ha : a ≤ k) (y : ℝ) :
    ‖coefficient a y‖ₑ ≤ 1 + ‖y‖ₑ ^ (k+1) := by
  have hfac : |(a.factorial : ℝ)| = (a.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg a.factorial)
  rw [Real.enorm_eq_ofReal_abs (coefficient a y), coefficient, abs_div, abs_pow, hfac]
  have he : |y| ^ a / (a.factorial : ℝ) ≤ |y| ^ a :=
    div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos a)
  refine (ENNReal.ofReal_le_ofReal (he.trans (show |y| ^ a ≤ 1 + |y| ^ (k+1) from ?_))).trans_eq ?_
  · by_cases hy : |y| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg _) hy).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ (le_of_not_ge hy) (ha.trans (Nat.le_succ _))).trans
        (le_add_of_nonneg_left zero_le_one)
  · rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]

public theorem coefficientWeight_bound [IsProbabilityMeasure μ] {Y : A → ℝ} (hY : Measurable Y)
    (hp : 1 ≤ p) (k : ℕ) {C : ℝ≥0∞}
    (hC : eLpNorm' Y (p * (k+1)) μ ≤ C) :
    eLpNorm' (fun a => coefficientWeight k (Y a)) p μ ≤ (k+1) * (1 + C ^ (k+1)) := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hg : Measurable (fun a => ‖Y a‖ₑ ^ (k+1)) := hY.enorm.pow_const _
  have hn : eLpNorm' (fun a => ‖Y a‖ₑ ^ (k+1)) p μ ≤ C ^ (k+1) := by
    rw [ennNorm_pow _ hp₀ (Nat.succ_ne_zero k)]
    exact pow_le_pow_left' (by simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Nat.cast_succ,
      Nat.cast_one] using hC) _
  have hb (a : ℕ) (ha : a ∈ Finset.range (k+1)) :
      eLpNorm' (fun q => ‖coefficient a (Y q)‖ₑ) p μ ≤ 1 + C ^ (k+1) := by
    refine (ennNorm_mono hp₀ (ae_of_all _ fun q =>
      coefficient_le_power (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) (Y q))).trans ?_
    exact (eLpNorm'_add_le (aestronglyMeasurable_const (b := (1 : ℝ≥0∞)))
      hg.aestronglyMeasurable hp).trans
        (add_le_add (by rw [eLpNorm'_const_of_isProbabilityMeasure _ hp₀, enorm_eq_self]) hn)
  refine (ennNorm_sum hp _ _ (fun a _ => ((coefficient_smooth a).continuous.measurable.comp hY).enorm)).trans ?_
  exact (Finset.sum_le_sum hb).trans_eq (by simp [mul_add])

end KPZ.Interval

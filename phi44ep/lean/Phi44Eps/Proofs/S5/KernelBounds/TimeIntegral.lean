module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals over heat times, split at `t = r²`

For a function `f` of the time that satisfies `f(t) ≤ C min(t r⁻⁵, t^{-3/2})` and `f(t) ≥ c t^{-3/2}` for `t ≥ r²`, the integral `∫₀^∞ t^γ f(t) dt` is comparable to `r^{2γ-1}`, with
constants that are uniform in `γ ∈ [-9/5, -1/5]`. This is the computation behind (e.ferro.kernels), `paper/phi44eps.tex`, line 972: `γ = -1-α/2` for `A` and `γ = α/2-1` for `A⁻¹`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.KernelBounds

theorem sq_rpow {r : ℝ} (hr : 0 < r) (γ : ℝ) : (r ^ 2) ^ γ = r ^ (2 * γ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num

/-- The times before `r²`, for `f(t) ≤ K t^s`. -/
theorem integral_head_le {f : ℝ → ℝ} {γ s K a : ℝ} (ha : 0 < a) (hγ : -1 < γ + s)
    (hf : ∀ t, 0 < t → f t ≤ K * t ^ s) (hint : IntegrableOn (fun t => t ^ γ * f t) (Ioi 0)) :
    ∫ t in Ioc 0 a, t ^ γ * f t ≤ K * (a ^ (γ + s + 1) / (γ + s + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => K * t ^ (γ + s)) (Ioc 0 a) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp (intervalIntegral.intervalIntegrable_rpow' hγ)).const_mul K
  refine (setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hi measurableSet_Ioc fun t ht => ?_).trans (le_of_eq ?_)
  · have h := mul_le_mul_of_nonneg_left (hf t ht.1) (Real.rpow_nonneg ht.1.le γ)
    rwa [mul_left_comm, ← Real.rpow_add ht.1] at h
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le ha.le, integral_rpow (Or.inl hγ),
      Real.zero_rpow (by linarith), sub_zero]

/-- The times after `r²`, for `f(t) ≤ C t^{-3/2}`. -/
theorem integral_tail_le {f : ℝ → ℝ} {γ C r : ℝ} (hr : 0 < r) (hγ : γ ≤ -(1 / 5)) (hC : 0 ≤ C)
    (hf : ∀ t, 0 < t → f t ≤ C * t ^ (-(3 / 2) : ℝ)) (hint : IntegrableOn (fun t => t ^ γ * f t) (Ioi 0)) :
    ∫ t in Ioi (r ^ 2), t ^ γ * f t ≤ 2 * C * r ^ (2 * γ - 1) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (γ + -(3 / 2))) (Ioi (r ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr2).const_mul C
  refine (setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hr2.le)) hi measurableSet_Ioi fun t ht => ?_).trans ?_
  · have ht0 : 0 < t := hr2.trans ht
    have h := mul_le_mul_of_nonneg_left (hf t ht0) (Real.rpow_nonneg ht0.le γ)
    rwa [mul_left_comm, ← Real.rpow_add ht0] at h
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr2, sq_rpow hr,
      show 2 * (γ + -(3 / 2) + 1) = 2 * γ - 1 by ring]
    have hp : 0 ≤ r ^ (2 * γ - 1) := by positivity
    have hq : -r ^ (2 * γ - 1) / (γ + -(3 / 2) + 1) ≤ 2 * r ^ (2 * γ - 1) := by
      rw [neg_div, ← div_neg, div_le_iff₀ (by linarith)]
      nlinarith
    calc C * (-r ^ (2 * γ - 1) / (γ + -(3 / 2) + 1)) ≤ C * (2 * r ^ (2 * γ - 1)) := by gcongr
      _ = _ := by ring

/-- The upper bound for all times. -/
theorem integral_time_le {f : ℝ → ℝ} {γ C r : ℝ} (hr : 0 < r) (hγ0 : -(9 / 5) ≤ γ) (hγ : γ ≤ -(1 / 5)) (hC : 0 ≤ C)
    (hf1 : ∀ t, 0 < t → f t ≤ C * (r ^ 5)⁻¹ * t) (hf : ∀ t, 0 < t → f t ≤ C * t ^ (-(3 / 2) : ℝ))
    (hint : IntegrableOn (fun t => t ^ γ * f t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), t ^ γ * f t ≤ 7 * C * r ^ (2 * γ - 1) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 := integral_head_le (s := 1) hr2 (by linarith) (fun t ht => by rw [Real.rpow_one]; exact hf1 t ht) hint
  have h2 := integral_tail_le hr hγ hC hf hint
  have hp : 0 ≤ r ^ (2 * γ - 1) := by positivity
  have h3 : C * (r ^ 5)⁻¹ * ((r ^ 2) ^ (γ + 1 + 1) / (γ + 1 + 1)) ≤ 5 * C * r ^ (2 * γ - 1) := by
    have he : (r ^ 5)⁻¹ * (r ^ 2) ^ (γ + 1 + 1) = r ^ (2 * γ - 1) := by
      rw [sq_rpow hr, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    calc C * (r ^ 5)⁻¹ * ((r ^ 2) ^ (γ + 1 + 1) / (γ + 1 + 1)) = C * (r ^ (2 * γ - 1) / (γ + 1 + 1)) := by rw [← he]; ring
      _ ≤ C * (5 * r ^ (2 * γ - 1)) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      _ = _ := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hr2.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hr2.le))]
  linarith

/-- The lower bound, from the times in `(r², 2r²]`. -/
theorem le_integral_time {f : ℝ → ℝ} {γ c r : ℝ} (hr : 0 < r) (hγ0 : -(9 / 5) ≤ γ) (hγ : γ ≤ -(1 / 5)) (hc : 0 ≤ c)
    (hf0 : ∀ t, 0 < t → 0 ≤ f t) (hf : ∀ t, r ^ 2 ≤ t → c * t ^ (-(3 / 2) : ℝ) ≤ f t)
    (hint : IntegrableOn (fun t => t ^ γ * f t) (Ioi 0)) :
    c / 16 * r ^ (2 * γ - 1) ≤ ∫ t in Ioi (0 : ℝ), t ^ γ * f t := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hsub : Ioc (r ^ 2) (2 * r ^ 2) ⊆ Ioi 0 := fun t ht => hr2.trans ht.1
  have h1 : ∫ t in Ioc (r ^ 2) (2 * r ^ 2), t ^ γ * f t ≤ ∫ t in Ioi (0 : ℝ), t ^ γ * f t :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (hf0 t ht))) hsub.eventuallyLE
  have h2 : ∫ _ in Ioc (r ^ 2) (2 * r ^ 2), c * (2 * r ^ 2) ^ (γ + -(3 / 2)) ≤ ∫ t in Ioc (r ^ 2) (2 * r ^ 2), t ^ γ * f t := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := hsub ht
    have h := mul_le_mul_of_nonneg_left (hf t ht.1.le) (Real.rpow_nonneg ht0.le γ)
    rw [mul_left_comm, ← Real.rpow_add ht0] at h
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)) hc
  refine le_trans ?_ (h2.trans h1)
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, Real.mul_rpow zero_le_two hr2.le, sq_rpow hr]
  have h16 : (1 / 16 : ℝ) ≤ 2 ^ (γ + -(3 / 2)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two (show (-4 : ℝ) ≤ γ + -(3 / 2) by linarith)
    refine le_trans (le_of_eq ?_) h
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    norm_num
  have he : r ^ 2 * r ^ (2 * (γ + -(3 / 2))) = r ^ (2 * γ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  calc c / 16 * r ^ (2 * γ - 1) = c * (1 / 16) * r ^ (2 * γ - 1) := by ring
    _ ≤ c * 2 ^ (γ + -(3 / 2)) * r ^ (2 * γ - 1) := by gcongr
    _ = _ := by rw [← he]; ring

/-- The Gamma function is between positive constants on `[1/5, 1]`. -/
theorem exists_Gamma_bounds : ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ s ∈ Icc (1 / 5 : ℝ) 1, m ≤ Real.Gamma s ∧ Real.Gamma s ≤ M := by
  have hc : ContinuousOn Real.Gamma (Icc (1 / 5) 1) := fun s hs =>
    (Real.differentiableAt_Gamma fun n => by
      have := hs.1
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith).continuousAt.continuousWithinAt
  have hne : (Icc (1 / 5 : ℝ) 1).Nonempty := ⟨1, by norm_num⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  exact ⟨_, Real.Gamma_pos_of_pos (by linarith [ha.1]), _, Real.Gamma_pos_of_pos (by linarith [hb.1]), fun s hs => ⟨hmin hs, hmax hs⟩⟩

end Phi44Eps.Proofs.KernelBounds

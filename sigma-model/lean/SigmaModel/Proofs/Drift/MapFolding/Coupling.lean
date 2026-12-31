module

public import SigmaModel.Statements.Drift.Map
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith

/-!
# Coupling and Taylor bounds for `DriftMapPeriod`

L2430–L2433. The drift coefficients bound the coupling multiplier
from below, and matching derivatives gives an entrywise remainder.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapFold

theorem coupling_lower_bound {B : ℝ} (hB : 0 < B) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ α ζ t : ℝ, |α| + |ζ| ≤ B → 0 ≤ t → t ≤ t₀ →
        1 / 2 ≤ driftCoupling α ζ t := by
  refine ⟨min 1 (1 / (2 * B)), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro α ζ t hαζ ht ht₀
  have ht₁ : t ≤ 1 := ht₀.trans (min_le_left _ _)
  have hsmall := ht₀.trans (min_le_right (1 : ℝ) (1 / (2 * B)))
  have hBt : B * t ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp hsmall
    nlinarith
  have hsq : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]
  have h1 := mul_le_mul_of_nonneg_right (neg_abs_le α) ht
  have h2 := mul_le_mul_of_nonneg_right (neg_abs_le ζ) (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left hsq (abs_nonneg ζ)
  have h4 := mul_le_mul_of_nonneg_right hαζ ht
  unfold driftCoupling
  linarith

private theorem taylorWithinEval_eq_zero {f : ℝ → ℝ} {t : ℝ} (n : ℕ)
    (h : ∀ j ≤ n, iteratedDerivWithin j f (Set.Icc 0 t) 0 = 0) :
    taylorWithinEval f n (Set.Icc 0 t) 0 t = 0 := by
  induction n with
  | zero =>
    have h₀ := h 0 (le_refl _)
    simpa using h₀
  | succ n ih =>
    rw [taylorWithinEval_succ, h (n + 1) (le_refl _), smul_zero, add_zero]
    exact ih (fun j hj => h j (hj.trans (Nat.le_succ _)))

theorem matched_taylor_bound {f g : ℝ → ℝ} {t C : ℝ} {n : ℕ}
    (ht : 0 < t) (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.Icc 0 t, ContDiffAt ℝ (n + 1 : ℕ) f u)
    (hg : ∀ u ∈ Set.Icc 0 t, ContDiffAt ℝ (n + 1 : ℕ) g u)
    (hmatch : ∀ j ≤ n, iteratedDeriv j f 0 = iteratedDeriv j g 0)
    (hb : ∀ u ∈ Set.Icc 0 t, |iteratedDeriv (n + 1) f u - iteratedDeriv (n + 1) g u| ≤ C) :
    |f t - g t| ≤ C * t ^ (n + 1) := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht.le⟩
  have hc : ContDiffOn ℝ (n + 1 : ℕ) (f - g) (Set.Icc 0 t) :=
    fun u hu => ((hf u hu).sub (hg u hu)).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ n) :
      iteratedDerivWithin j (f - g) (Set.Icc 0 t) 0 = 0 := by
    have hj' : (j : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by exact_mod_cast hj.trans (Nat.le_succ n)
    have hf' := (hf 0 hzero).of_le hj'
    have hg' := (hg 0 hzero).of_le hj'
    change iteratedDerivWithin j (fun x => f x - g x) (Set.Icc 0 t) 0 = 0
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) (hf'.sub hg') hzero]
    change iteratedDeriv j (f - g) 0 = 0
    rw [iteratedDeriv_sub hf' hg', hmatch j hj, sub_self]
  have hder (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
      ‖iteratedDerivWithin (n + 1) (f - g) (Set.Icc 0 t) u‖ ≤ C := by
    change ‖iteratedDerivWithin (n + 1) (fun x => f x - g x) (Set.Icc 0 t) u‖ ≤ C
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) ((hf u hu).sub (hg u hu)) hu]
    change ‖iteratedDeriv (n + 1) (f - g) u‖ ≤ C
    rw [iteratedDeriv_sub (hf u hu) (hg u hu), Real.norm_eq_abs]
    exact hb u hu
  have h := taylor_mean_remainder_bound ht.le hc ⟨ht.le, le_rfl⟩ hder
  rw [taylorWithinEval_eq_zero n hj, sub_zero, sub_zero, Real.norm_eq_abs] at h
  exact h.trans (div_le_self (mul_nonneg hC (pow_nonneg ht.le _))
    (by exact_mod_cast n.factorial_pos))

end SigmaModel.DriftMapFold

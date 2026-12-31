module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Statements.S5.KernelStatements
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The kernel of the flow decays exponentially, uniformly on compact intervals of lengths

Paper `paper/phi44eps.tex`, line 1743: "`K_R(x) ≤ Ce^{-|x|}` uniformly for `R` in a compact subset of `(0,R₁]`". For `R ≥ 1` this is (e.ferro.heat) with `a = max(R₁,1)`, for `R ≤ 1` the bound
`(6R²)^m/m!`, `m = |x|₁`.

* `exists_smoothingKernel_le`: the bound of `K_R`, `0 ≤ R ≤ R₁`.
* `exists_flowKernel_le`: the bound of `α d_R K_R`, `R₀ ≤ R ≤ R₁`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.FlowSeries

theorem exists_smoothingKernel_le (R₁ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → R ≤ R₁ → ∀ x : Site, smoothingKernel R x ≤ C * Real.exp (-siteNorm x) := by
  obtain ⟨h1, -, h3⟩ := heatKernelBounds
  set a := max R₁ 1 with ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C, hC⟩ := h1 0 a ha0
  refine ⟨max |C| (Real.exp (6 * Real.exp 1)), (abs_nonneg C).trans (le_max_left _ _), fun R hR hR₁ x => ?_⟩
  have hx := FiniteSet.siteNorm_nonneg x
  rcases le_total 1 R with h | h
  · have hR0 : 0 < R := one_pos.trans_le h
    have h4 := hC (R ^ 2) (one_le_pow₀ h) x [] rfl
    simp only [iteratedLatticeDiff, List.foldr_nil] at h4
    rw [Real.sqrt_sq hR0.le] at h4
    have h5 : (R ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ h) (by norm_num)
    have h6 : siteNorm x ≤ a * siteNorm x / R := by
      rw [le_div_iff₀ hR0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hR₁.trans (le_max_left _ _)) hx
    have h7 : 0 ≤ (R ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) := Real.rpow_nonneg (sq_nonneg R) _
    calc smoothingKernel R x ≤ |heatKernel (R ^ 2) x| := le_abs_self _
      _ ≤ C * (R ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) * Real.exp (-(a * siteNorm x / R)) := h4
      _ ≤ |C| * Real.exp (-siteNorm x) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg h6)) (Real.exp_pos _).le (abs_nonneg C)
          exact (mul_le_mul_of_nonneg_right (le_abs_self C) h7).trans (mul_le_of_le_one_right (abs_nonneg C) h5)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have ht : R ^ 2 ≤ 1 := pow_le_one₀ hR h
    have h4 := h3 (R ^ 2) (sq_nonneg R) ht x
    set m := siteOneNorm x
    have h5 : siteNorm x ≤ m := KernelBounds.siteNorm_le_siteOneNorm x
    have h6 : (6 : ℝ) ^ m / m.factorial ≤ Real.exp (6 * Real.exp 1) * Real.exp (-m) := by
      have h7 := Real.pow_div_factorial_le_exp (6 * Real.exp 1) (by positivity) m
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      refine le_trans (le_of_eq ?_) h7
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      ring
    calc smoothingKernel R x ≤ (6 * R ^ 2) ^ m / m.factorial := h4
      _ ≤ 6 ^ m / m.factorial := by gcongr; linarith
      _ ≤ _ := h6
      _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (neg_le_neg h5)) (Real.exp_pos _).le ((abs_nonneg C).trans (le_max_left _ _))

theorem smoothingKernel_nonneg (R : ℝ) (x : Site) : 0 ≤ smoothingKernel R x := Kernels.heatKernel_nonneg (sq_nonneg R) x

/-- `α d_R > 0`. -/
theorem flowFactor_pos {ε R : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) : 0 < alphaExp ε * cutMass ε R := by
  have h1 : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have h2 : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hε.2])
  exact mul_pos h1 (div_pos (Real.rpow_pos_of_pos hR _) h2)

theorem flowKernel_nonneg {ε R : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (x : Site) : 0 ≤ flowKernel ε R x :=
  mul_nonneg (flowFactor_pos hε hR).le (smoothingKernel_nonneg R x)

theorem exists_flowKernel_le {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R₀ : ℝ} (hR₀ : 0 < R₀) (R₁ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ∈ Set.Icc R₀ R₁, ∀ x : Site, flowKernel ε R x ≤ C * Real.exp (-siteNorm x) := by
  obtain ⟨C, hC0, hC⟩ := exists_smoothingKernel_le R₁
  have h1 : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have h2 : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hε.2])
  refine ⟨alphaExp ε * cutMass ε R₀ * C, mul_nonneg (flowFactor_pos hε hR₀).le hC0, fun R hR x => ?_⟩
  have h3 : cutMass ε R ≤ cutMass ε R₀ := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR₀ hR.1 (neg_nonpos.2 h1.le)) h2.le
  rw [mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 h1.le) (hC R (hR₀.le.trans hR.1) hR.2 x) (smoothingKernel_nonneg R x) (flowFactor_pos hε hR₀).le

/-- `J_R` is an interaction kernel, `0 < R < ∞`. -/
theorem isInteractionKernel_cutKernel {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ} (hR : 0 < R) :
    IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := by
  have h := ((interactionIncreases ε hε lam).1 _ (ENNReal.ofReal_pos.2 hR)).1
  simpa [cutInteraction, cutKernelTop, ENNReal.toReal_ofReal hR.le] using h

end Phi44Eps.Proofs.FlowSeries

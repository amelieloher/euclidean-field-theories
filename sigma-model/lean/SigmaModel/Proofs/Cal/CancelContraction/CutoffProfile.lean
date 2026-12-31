module

public import SigmaModel.Defs.Compact.Tests
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Derivatives of the cancellation cutoff factors, P2:L4914–4918 and P2:L4938
These estimates apply to an arbitrary profile and finitely many bonds.
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Filter Metric
open scoped Topology NNReal

private theorem profile_lipschitz (χ : PassProfile 1 2) :
    ∃ C : ℝ≥0, LipschitzWith C χ.f := by
  have hs : ContDiff ℝ 1 χ.f := χ.smooth.of_le (by simp)
  have hcont := hs.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image
    hcont.norm.continuousOn
  let D : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  refine ⟨D, lipschitzWith_of_nnnorm_deriv_le (hs.differentiable one_ne_zero) fun x => ?_⟩
  change ‖deriv χ.f x‖ ≤ max 0 C
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · have hflat : deriv χ.f x = 0 := by
      rcases (show x < 1 ∨ 2 < x by
        by_cases h : x < 1
        · exact Or.inl h
        · exact Or.inr (lt_of_not_ge fun h₂ => hx ⟨le_of_not_gt h, h₂⟩)) with h | h
      · refine ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [gt_mem_nhds h] with y hy
        exact χ.one y hy.le
      · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [lt_mem_nhds h] with y hy
        exact χ.zero y hy.le
    simp [hflat]

/-- A norm cutoff is smooth even at zero, and has one inverse scale in its first derivative. -/
theorem norm_cutoff_derivative (χ : PassProfile 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ}, 0 < ε →
      ContDiff ℝ (⊤ : ℕ∞) (fun v : E => χ.f (‖v‖ / ε)) ∧
      ∀ v : E, ‖fderiv ℝ (fun w : E => χ.f (‖w‖ / ε)) v‖ ≤ C / ε := by
  obtain ⟨C, hC⟩ := profile_lipschitz χ
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro E _ _ ε hε
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hv : v = 0
    · subst v
      have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E => (1 : ℝ)) 0 := contDiffAt_const
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : E) hε] with w hw
      have h := mem_ball_zero_iff.1 hw
      exact χ.one _ ((div_le_iff₀ hε).2 (by simpa using h.le))
    · exact χ.smooth.contDiffAt.comp _ ((contDiffAt_norm ℝ hv).div_const ε)
  · intro v
    let k : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
    have hLip : LipschitzWith (C * k) (fun w : E => χ.f (‖w‖ / ε)) := by
      refine hC.comp (LipschitzWith.of_dist_le_mul fun x y => ?_)
      change |‖x‖ / ε - ‖y‖ / ε| ≤ ε⁻¹ * dist x y
      rw [← sub_div, abs_div, abs_of_pos hε, div_eq_inv_mul, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_nonneg.mpr hε.le)
    exact (norm_fderiv_le_of_lipschitz ℝ (x₀ := v) hLip).trans_eq (by
      change (C : ℝ) * ε⁻¹ = (C : ℝ) / ε
      rw [div_eq_mul_inv])

/-- A product of bounded scalar passes adds the first derivative bounds of its factors. -/
theorem product_pass_derivative {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Finset J) (f : J → X → ℝ) (x w : X) (B : J → ℝ)
    (hf : ∀ j ∈ S, DifferentiableAt ℝ (f j) x)
    (hbound : ∀ j ∈ S, ‖f j x‖ ≤ 1)
    (hder : ∀ j ∈ S, ‖fderiv ℝ (f j) x w‖ ≤ B j) :
    ‖fderiv ℝ (fun v => ∏ j ∈ S, f j v) x w‖ ≤ ∑ j ∈ S, B j := by
  classical
  rw [fderiv_finsetProd hf, sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [smul_apply, norm_smul]
  have hprod : ‖∏ k ∈ S.erase j, f k x‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k hk =>
      hbound k (Finset.mem_of_mem_erase hk)
  exact (mul_le_of_le_one_left (norm_nonneg _) hprod).trans (hder j hj)

end SigmaModel.CalCancelContraction

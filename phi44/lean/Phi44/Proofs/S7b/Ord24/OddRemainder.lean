module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Comparing the odd-path double integral to a constant

The area of the parameter triangle is one half, as used in paper
line 1491. Uniform error bounds are propagated through both integrals
with integrability supplied by continuity.
-/

open MeasureTheory Set intervalIntegral

namespace Phi44.Proofs.Ord24

/-- Subtracting a constant (A) inside the odd-path integrand subtracts
(A/2) after integration, and the error has the same factor. -/
public theorem oddRemainder {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {A C : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, |g t - A| ≤ C) :
    |(∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, g t) - A / 2| ≤ C / 2 := by
  let R := fun t => g t - A
  let F := fun s => ∫ t in (0 : ℝ)..s, R t
  let G := fun s => ∫ t in (0 : ℝ)..s, g t
  have hR : ContinuousOn R (Icc (0 : ℝ) 1) := hg.sub continuousOn_const
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact continuousOn_primitive_interval' (hg.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact continuousOn_primitive_interval' (hR.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : F s = G s - A * s := by
    have hsub : uIcc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs
    unfold F R G
    rw [intervalIntegral.integral_sub (hg.mono hsub).intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s A]
  have hi (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |F s| ≤ C * s := by
    have hh (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) s) : ‖R t‖ ≤ C := by
      rw [Real.norm_eq_abs]
      exact h t (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hs (uIoc_subset_uIcc ht))
    simpa only [F, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] using norm_integral_le_of_norm_le_const hh
  have heq : (∫ s in (0 : ℝ)..1, F s) = (∫ s in (0 : ℝ)..1, G s) - A / 2 := by
    have hi : IntervalIntegrable (fun s : ℝ => A * s) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [integral_congr (fun s hs => he s (by simpa only [uIcc_of_le zero_le_one] using hs)),
      intervalIntegral.integral_sub (hG.intervalIntegrable_of_Icc zero_le_one) hi,
      intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  change |(∫ s in (0 : ℝ)..1, G s) - A / 2| ≤ _
  rw [← heq]
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, |F s| := abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, C * s :=
      integral_mono_on zero_le_one (hF.abs.intervalIntegrable_of_Icc zero_le_one)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) hi
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      norm_num
      ring

end Phi44.Proofs.Ord24

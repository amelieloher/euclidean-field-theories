module

public import SigmaModel.Defs.Spin.Action
import Mathlib.Tactic.Ring

/-!
# Kinetic cancellation for SpinActionExpansion

The zero mass of the truncated kernel at L3254–L3260 makes the leading
kinetic term in L3324 the periodized bilinear energy.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem kinetic_quadratic_sum {G : Type} [AddCommGroup G] [Fintype G]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Periods G) (s : Finset Lattice) (a : Lattice → ℝ) (ha : ∑ v ∈ s, a v = 0)
    (u : G → E) :
    (∑ x, ∑ v ∈ s, a v * (-‖u x - u (x + T.proj v)‖ ^ 2 / 2)) =
      ∑ x, ∑ v ∈ s, a v * inner ℝ (u x) (u (x + T.proj v)) := by
  have hconst : (∑ x, ∑ v ∈ s, a v * ‖u x‖ ^ 2) = 0 := by
    simp only [← Finset.sum_mul, ha, zero_mul, Finset.sum_const_zero]
  have hshift (v : Lattice) : (∑ x, ‖u (x + T.proj v)‖ ^ 2) = ∑ x, ‖u x‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (T.proj v)) _ _ (fun _ => rfl)
  have hconst' : (∑ x, ∑ v ∈ s, a v * ‖u (x + T.proj v)‖ ^ 2) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hshift, ← Finset.sum_mul, ha, zero_mul]
  have hloc (x : G) (v : Lattice) :
      a v * (-‖u x - u (x + T.proj v)‖ ^ 2 / 2) =
        a v * inner ℝ (u x) (u (x + T.proj v)) -
          a v * ‖u x‖ ^ 2 / 2 - a v * ‖u (x + T.proj v)‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real]
    ring
  simp_rw [hloc, Finset.sum_sub_distrib, ← Finset.sum_div, hconst, hconst', zero_div, sub_zero]

theorem truncated_coeff_weight {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (σ a : ℝ) (hσ : 0 ≤ σ) (ha : a ≤ F.rate) :
    (∑ z ∈ spinActionSites σ, |spinActionKernel σ κ z| * Real.exp (a * euclNorm z)) ≤
      2 * F.upper := by
  let S := spinActionSites σ
  have h0 : (0 : Lattice) ∈ S := by
    refine Finset.mem_filter.mpr ⟨spinWindow_centre _ _, ?_⟩
    simpa [euclNorm] using pow_nonneg hσ 5
  have hoff (z : Lattice) (hz : z ∈ S.erase 0) : spinActionKernel σ κ z = κ z := by
    rcases Finset.mem_erase.mp hz with ⟨hn, hs⟩
    simp [spinActionKernel, hn, hs, S] at *
  have hsum₁ : (∑ z ∈ S.erase 0, |κ z| * Real.exp (a * euclNorm z)) ≤ F.upper := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay (S.erase 0))
    rw [mul_comm |κ z|]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))) (abs_nonneg _)
  have hsum₂ : (∑ z ∈ S.erase 0, |κ z|) ≤ F.upper := by
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hκ.decay (S.erase 0))
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))
  change (∑ z ∈ S, |spinActionKernel σ κ z| * Real.exp (a * euclNorm z)) ≤ _
  rw [← Finset.sum_erase_add (f := fun z => |spinActionKernel σ κ z| *
    Real.exp (a * euclNorm z)) _ h0]
  have hdiag : |spinActionKernel σ κ 0| * Real.exp (a * euclNorm 0) ≤ F.upper := by
    simp only [spinActionKernel, ite_true, abs_neg, euclNorm, Pi.zero_apply, Int.cast_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_zero, mul_zero,
      Real.exp_zero, mul_one]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hsum₂
  have h := Finset.sum_congr (s₁ := S.erase 0) rfl
    (fun z hz => congrArg (fun x : ℝ => |x| * Real.exp (a * euclNorm z)) (hoff z hz))
  rw [h]
  linarith only [hsum₁, hdiag]

end

end SigmaModel.SpinActionExpansion

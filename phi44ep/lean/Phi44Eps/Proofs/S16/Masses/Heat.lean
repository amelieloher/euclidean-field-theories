module

public import Phi44Eps.Defs.Core.Kernels
import Phi44Eps.Proofs.Foundations.Periodisation.Images
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.SourceLimit.Decay

/-!
# Exponential decay of the heat kernels of the tori

Paper `paper/phi44eps.tex`, line 6019, for the first two terms of (e.obs.heat). On `ℤ³` this is (e.ferro.heat), line 970. The heat kernel of the torus is the sum over the periodic images. The image of `x` with
the index `z` has at least the distance `|x|` and at least the distance `N|z|/6` from the origin. So for times `t ≤ N²` the images lose one half of the rate and a constant factor.
-/

public section

open Finset

namespace Phi44Eps.Proofs.ObsMasses

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem torusProj_image (x : TorusSite N) (z : Site) : torusProj N (torusRep x + (N : ℤ) • z) = x := by
  refine Eq.trans ?_ (torusProj_torusRep x)
  funext k
  simp [torusProj]

/-- The distance of the images from the origin, in terms of their index. -/
private theorem image_index_le (x : TorusSite N) (z : Site) : (N : ℝ) * siteNorm z ≤ 6 * siteNorm (torusRep x + (N : ℤ) • z) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk (k : Fin 3) : (N : ℝ) * |(z k : ℝ)| ≤ 2 * siteNorm (torusRep x + (N : ℤ) • z) := by
    have h1 := KernelBounds.abs_coord_le_siteNorm (torusRep x + (N : ℤ) • z) k
    have h2 : 2 * |(torusRep x k : ℝ)| ≤ N := by
      have h : 2 * (torusRep x k).natAbs ≤ N := by
        simp only [torusRep, Int.natAbs_neg]
        have := ZMod.natAbs_valMinAbs_le (-(x k))
        omega
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h
    have h3 : (((torusRep x + (N : ℤ) • z) k : ℤ) : ℝ) = torusRep x k + N * z k := by simp
    rw [h3] at h1
    have h4 : (N : ℝ) * |(z k : ℝ)| ≤ |(torusRep x k + N * z k : ℝ)| + |(torusRep x k : ℝ)| := by
      rw [← abs_of_nonneg hN, ← abs_mul, abs_of_nonneg hN]
      calc |(N * z k : ℝ)| = |(torusRep x k + N * z k : ℝ) - torusRep x k| := by rw [add_sub_cancel_left]
        _ ≤ _ := abs_sub _ _
    rcases eq_or_ne (z k) 0 with h0 | h0
    · rw [h0, Int.cast_zero, abs_zero, mul_zero]
      exact mul_nonneg zero_le_two (FiniteSet.siteNorm_nonneg _)
    · have h5 : (1 : ℝ) ≤ |(z k : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      nlinarith [mul_le_mul_of_nonneg_left h5 hN]
  calc (N : ℝ) * siteNorm z ≤ N * ∑ k, |(z k : ℝ)| := mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_sum z) hN
    _ = ∑ k, (N : ℝ) * |(z k : ℝ)| := mul_sum _ _ _
    _ ≤ ∑ _k : Fin 3, 2 * siteNorm (torusRep x + (N : ℤ) • z) := sum_le_sum fun k _ => hk k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The heat kernels of the tori at the times between `r²/2` and `r²`, for `r ≤ N`, with an absolute constant. -/
theorem exists_torusHeat_decay : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r t : ℝ), 2 ≤ r → r ≤ N → r ^ 2 / 2 ≤ t → t ≤ r ^ 2 → ∀ x : TorusSite N,
    torusHeatKernel N t x ≤ C * r ^ (-3 : ℝ) * Real.exp (-(torusNorm x / (2 * r))) := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 1 one_pos
  have hs : Summable fun z : Site => Real.exp (-(1 / 12 * siteNorm z)) := by
    simpa only [pow_zero, mul_one] using SourceLimit.summable_exp_mul_pow (c := 1 / 12) (by norm_num) 0
  set S : ℝ := ∑' z : Site, Real.exp (-(1 / 12 * siteNorm z))
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨8 * |C| * S + 1, by positivity, fun N _ r t hr hrN ht htr x => ?_⟩
  have hr0 : 0 < r := by linarith
  have ht1 : 1 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hsq : √t ≤ r := (Real.sqrt_le_sqrt htr).trans_eq (Real.sqrt_sq hr0.le)
  have hsq0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hp : t ^ (-((3 + (0 : ℕ) : ℝ) / 2)) ≤ 8 * r ^ (-3 : ℝ) := by
    have h1 : (r / 2) ^ 2 ≤ t := by nlinarith
    calc t ^ (-((3 + (0 : ℕ) : ℝ) / 2)) ≤ ((r / 2) ^ 2) ^ (-((3 + (0 : ℕ) : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      _ = (r / 2) ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ = 8 * r ^ (-3 : ℝ) := by
          rw [Real.div_rpow hr0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
          norm_num
  have hr3 : 0 < r ^ (-3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hterm (z : Site) : heatKernel t (torusRep x + (N : ℤ) • z) ≤
      8 * |C| * r ^ (-3 : ℝ) * Real.exp (-(torusNorm x / (2 * r))) * Real.exp (-(1 / 12 * siteNorm z)) := by
    set y : Site := torusRep x + (N : ℤ) • z with hy
    have h1 : torusNorm x ≤ siteNorm y := by
      have h := FiniteSet.torusNorm_torusProj_le (N := N) y
      rwa [hy, torusProj_image] at h
    have h2 : r * siteNorm z ≤ 6 * siteNorm y := (mul_le_mul_of_nonneg_right hrN (FiniteSet.siteNorm_nonneg z)).trans (image_index_le x z)
    have h3 : torusNorm x / (2 * r) + 1 / 12 * siteNorm z ≤ 1 * siteNorm y / √t := by
      calc torusNorm x / (2 * r) + 1 / 12 * siteNorm z = (torusNorm x / 2 + r * siteNorm z / 12) / r := by field_simp
        _ ≤ siteNorm y / r := div_le_div_of_nonneg_right (by linarith) hr0.le
        _ ≤ siteNorm y / √t := div_le_div_of_nonneg_left (FiniteSet.siteNorm_nonneg y) hsq0 hsq
        _ = _ := by rw [one_mul]
    have h4 := (le_abs_self _).trans (hC t ht1 y [] rfl)
    calc heatKernel t y ≤ C * t ^ (-((3 + (0 : ℕ) : ℝ) / 2)) * Real.exp (-(1 * siteNorm y / √t)) := h4
      _ ≤ |C| * (8 * r ^ (-3 : ℝ)) * Real.exp (-(torusNorm x / (2 * r) + 1 / 12 * siteNorm z)) := by
          gcongr
          exact le_abs_self C
      _ = _ := by rw [neg_add, Real.exp_add]; ring
  have hsum := hasSum_le hterm ((torusKernelPeriodisation N x).1 t ht0.le) (hs.hasSum.mul_left _)
  calc torusHeatKernel N t x ≤ 8 * |C| * r ^ (-3 : ℝ) * Real.exp (-(torusNorm x / (2 * r))) * S := hsum
    _ = 8 * |C| * S * r ^ (-3 : ℝ) * Real.exp (-(torusNorm x / (2 * r))) := by ring
    _ ≤ _ := by gcongr; linarith

end Phi44Eps.Proofs.ObsMasses

module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear functionals of the windows `D_{r,R}`

Paper `paper/phi44eps.tex`, (e.obs.mixture), line 6055. The kernel of `D_{r,R}`, `r ≤ R < ∞`, is a mixture of the heat kernels `p_t` with `r² < t ≤ R²`. So a bound of the numbers `∑ₓ w(x) p_t(x)` by an
affine function `A + Bt` of the time gives a bound of `∑ₓ w(x) D_{r,R}(x)` (`sum_mul_window_le`). All bounds of Lemma 16.1 are of this kind, with weights `w` of both signs. The constant `A` may be
negative. Here `∫ t^{-α/2} dt` up to `R²` converges since `α < 2` (line 6082).
-/

public section

open Finset MeasureTheory Set

namespace Phi44Eps.Proofs.MobilityBounds

variable {N : ℕ} [NeZero N]

private theorem continuous_torusHeat (x : TorusSite N) : Continuous fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

private theorem torusHeat_le_one {t : ℝ} (ht : 0 ≤ t) (x : TorusSite N) : torusHeatKernel N t x ≤ 1 := by
  rw [← Kernels.sum_torusHeatKernel N t]
  exact single_le_sum (f := fun y => torusHeatKernel N t y) (fun y _ => Kernels.torusHeatKernel_nonneg N ht y) (Finset.mem_univ x)

private theorem integrableOn_heat {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (x : TorusSite N) :
    IntegrableOn (fun t => torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2)) (Ioi (r ^ 2)) := by
  have hr2 : 0 < r ^ 2 := by positivity
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by rw [alphaExp]; linarith) hr2)
    ((continuous_torusHeat x).measurable.mul (by fun_prop)).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := hr2.trans ht
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg ht0.le _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_of_nonneg (Kernels.torusHeatKernel_nonneg N ht0.le x)]
  exact mul_le_of_le_one_left hp (torusHeat_le_one ht0.le x)

private theorem window_eq {ε r R : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hrR : r ≤ R) (x : TorusSite N) :
    torusWindowKernel N ε r (.ofReal R) x = subordConst ε * ∫ t in Ioc (r ^ 2) (R ^ 2), torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2) := by
  have hle : r ^ 2 ≤ R ^ 2 := by gcongr
  have hi := integrableOn_heat (ε := ε) hε hr x
  have h := setIntegral_union (Ioc_disjoint_Ioi_same (a := r ^ 2) (b := R ^ 2)) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hle))
  rw [Ioc_union_Ioi_eq_Ioi hle] at h
  rw [torusWindowKernel_ofReal N ε r (hr.trans_le hrR), torusCutKernel, torusCutKernel, h]
  ring

/-- **Linear functionals of a window.** If `∑ₓ w(x) p_t(x) ≤ A + Bt` for `r² < t ≤ R²`, then `∑ₓ w(x) D_{r,R}(x) ≤ A (d_r - d_R) + 4 B R² d_R`. -/
theorem sum_mul_window_le {ε r R : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hr : 0 < r) (hrR : r ≤ R) (w : TorusField N) {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t, r ^ 2 < t → t ≤ R ^ 2 → ∑ x, w x * torusHeatKernel N t x ≤ A + B * t) :
    ∑ x, w x * torusWindowKernel N ε r (.ofReal R) x ≤ A * (cutMass ε r - cutMass ε R) + 4 * B * (R ^ 2 * cutMass ε R) := by
  have hR := hr.trans_le hrR
  have hr2 : 0 < r ^ 2 := by positivity
  have hle : r ^ 2 ≤ R ^ 2 := by gcongr
  set β := alphaExp ε / 2 with hβ
  have hβ0 : 3 / 4 ≤ β := by rw [hβ, alphaExp]; linarith
  have hβ1 : β ≤ 4 / 5 := by rw [hβ, alphaExp]; linarith
  have hΓ : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hc : subordConst ε = β / Real.Gamma (1 - β) := rfl
  have hc0 : 0 < subordConst ε := by rw [hc]; positivity
  have h0 : (0 : ℝ) ∉ uIcc (r ^ 2) (R ^ 2) := by
    rw [uIcc_of_le hle]
    exact fun h => absurd h.1 (not_le.2 hr2)
  have hi (x : TorusSite N) := (integrableOn_heat (ε := ε) hε hr x).mono_set (Ioc_subset_Ioi_self : Ioc (r ^ 2) (R ^ 2) ⊆ _)
  have i1 : IntegrableOn (fun t : ℝ => t ^ (-1 - β)) (Ioc (r ^ 2) (R ^ 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (intervalIntegral.intervalIntegrable_rpow (.inr h0))
  have i2 : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc (r ^ 2) (R ^ 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 (intervalIntegral.intervalIntegrable_rpow (.inr h0))
  have e1 : ∫ t in Ioc (r ^ 2) (R ^ 2), t ^ (-1 - β) = (r ^ (-alphaExp ε) - R ^ (-alphaExp ε)) / β := by
    rw [← intervalIntegral.integral_of_le hle, integral_rpow (.inr ⟨by linarith, h0⟩), show -1 - β + 1 = -β by ring, KernelBounds.sq_rpow hr, KernelBounds.sq_rpow hR,
      show 2 * -β = -alphaExp ε by rw [hβ]; ring]
    field_simp
    ring
  have e2 : ∫ t in Ioc (r ^ 2) (R ^ 2), t ^ (-β) ≤ R ^ 2 * R ^ (-alphaExp ε) / (1 - β) := by
    rw [← intervalIntegral.integral_of_le hle, integral_rpow (.inl (by linarith)), show -β + 1 = 1 - β by ring, KernelBounds.sq_rpow hR]
    have e3 : R ^ (2 * (1 - β)) = R ^ 2 * R ^ (-alphaExp ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR]
      congr 1
      rw [hβ]
      push_cast
      ring
    rw [e3]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    linarith [Real.rpow_nonneg hr2.le (1 - β)]
  have e4 : ∑ x, w x * torusWindowKernel N ε r (.ofReal R) x = subordConst ε * ∫ t in Ioc (r ^ 2) (R ^ 2), (∑ x, w x * torusHeatKernel N t x) * t ^ (-1 - β) := by
    simp only [sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun x _ => (hi x).const_mul (w x), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, window_eq hε hr hrR]
    ring
  have i3 : IntegrableOn (fun t => (∑ x, w x * torusHeatKernel N t x) * t ^ (-1 - β)) (Ioc (r ^ 2) (R ^ 2)) := by
    simp only [sum_mul, mul_assoc]
    exact integrable_finsetSum _ fun x _ => (hi x).const_mul (w x)
  have e5 : ∫ t in Ioc (r ^ 2) (R ^ 2), (∑ x, w x * torusHeatKernel N t x) * t ^ (-1 - β) ≤ ∫ t in Ioc (r ^ 2) (R ^ 2), (A * t ^ (-1 - β) + B * t ^ (-β)) := by
    refine setIntegral_mono_on i3 ((i1.const_mul A).add (i2.const_mul B)) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := hr2.trans ht.1
    have e6 : t ^ (-β) = t * t ^ (-1 - β) := by
      rw [← Real.rpow_one_add' ht0.le (by linarith)]
      congr 1
      ring
    rw [e6]
    refine (mul_le_mul_of_nonneg_right (h t ht.1 ht.2) (Real.rpow_nonneg ht0.le _)).trans_eq ?_
    ring
  rw [integral_add (i1.const_mul A) (i2.const_mul B), integral_const_mul, integral_const_mul, e1] at e5
  have hRα : 0 < R ^ 2 * R ^ (-alphaExp ε) := mul_pos (by positivity) (Real.rpow_pos_of_pos hR _)
  have hb : β / (1 - β) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc _ ≤ subordConst ε * (A * ((r ^ (-alphaExp ε) - R ^ (-alphaExp ε)) / β) + B * (R ^ 2 * R ^ (-alphaExp ε) / (1 - β))) := by
        rw [e4]
        exact mul_le_mul_of_nonneg_left (e5.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e2 hB))) hc0.le
    _ = A * (cutMass ε r - cutMass ε R) + β / (1 - β) * (B * (R ^ 2 * cutMass ε R)) := by
        have : β ≠ 0 := by linarith
        have : 1 - β ≠ 0 := by linarith
        simp only [cutMass, ← hβ, hc]
        field_simp
    _ ≤ A * (cutMass ε r - cutMass ε R) + 4 * (B * (R ^ 2 * cutMass ε R)) := by
        have h6 : 0 ≤ R ^ 2 * cutMass ε R := by
          rw [cutMass, ← mul_div_assoc]
          exact div_nonneg hRα.le hΓ.le
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (mul_nonneg hB h6))
    _ = _ := by ring

end Phi44Eps.Proofs.MobilityBounds

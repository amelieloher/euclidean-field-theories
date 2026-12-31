module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S7.Coupling.Kernel
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The moments of `K_R` in units of `R`

Paper `paper/phi44eps.tex`, lines 2010–2014 and 2191. For `R ≥ 1` the density `k_R` is bounded, and all moments of `K_R` in units of `R` are bounded. The moments follow from the exponential
moments of the heat kernel, `∑ₓ K_R(x) e^{θ·x} = exp(R² ∑ₖ 2(cosh θₖ - 1))` with `θₖ = ±1/R`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

theorem exists_scaledKernel_bound : ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site, R ^ 3 * smoothingKernel R x ≤ D := by
  obtain ⟨D, hD, h⟩ := Coupling.exists_scaledKernel_test
  refine ⟨D, hD, fun R hR x => ?_⟩
  obtain ⟨f, -, hf, he⟩ := h R hR
  have h1 : f (scaledSite R x) = R ^ 3 * smoothingKernel R x := he x
  rw [← h1]
  exact (le_abs_self _).trans (hf _)

/-- The signs `±1/R`. -/
private noncomputable def signs (R : ℝ) (s : Fin 3 → Bool) (k : Fin 3) : ℝ := if s k then R⁻¹ else -R⁻¹

private theorem cosh_le {u : ℝ} (hu : |u| ≤ 1) : 2 * (Real.cosh u - 1) ≤ 2 * u ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq u
  have h2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
  have h3 := Real.abs_exp_sub_one_sub_id_le (x := u ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have h4 := (le_abs_self _).trans h3
  nlinarith [sq_nonneg u]

private theorem rate_le {R : ℝ} (hR : 1 ≤ R) (s : Fin 3 → Bool) : R ^ 2 * Cutoff.expRate (signs R s) ≤ 6 := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have h (k : Fin 3) : 2 * (Real.cosh (signs R s k) - 1) ≤ 2 * (R⁻¹) ^ 2 := by
    have h1 : signs R s k ^ 2 = R⁻¹ ^ 2 := by unfold signs; split_ifs <;> ring
    rw [← h1]
    refine cosh_le ?_
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, h1, one_pow]
    exact pow_le_one₀ (inv_nonneg.2 hR0.le) (inv_le_one_of_one_le₀ hR)
  have h2 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 3))) => h k
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  calc _ ≤ R ^ 2 * ((3 : ℕ) * (2 * R⁻¹ ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 6 := by push_cast; field_simp; try norm_num

private theorem exp_norm_le {R : ℝ} (hR : 0 < R) (x : Site) : Real.exp (siteNorm x / R) ≤ ∑ s : Fin 3 → Bool, Cutoff.expWeight (signs R s) x := by
  let s : Fin 3 → Bool := fun k => decide (0 ≤ x k)
  refine le_trans ?_ (single_le_sum (f := fun s => Cutoff.expWeight (signs R s) x) (fun s _ => Cutoff.expWeight_nonneg _ _) (mem_univ s))
  refine Real.exp_le_exp.2 ?_
  have h1 : ∑ k, signs R s k * (x k : ℝ) = R⁻¹ * ∑ k, |(x k : ℝ)| := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : 0 ≤ x k
    · have : (0 : ℝ) ≤ x k := Int.cast_nonneg hk
      simp [signs, s, hk, abs_of_nonneg this]
    · have : (x k : ℝ) ≤ 0 := Int.cast_nonpos.2 (not_le.1 hk).le
      simp [signs, s, hk, abs_of_nonpos this]
  rw [h1, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR.le)
  have h2 := KernelBounds.siteNorm_le_siteOneNorm x
  refine h2.trans_eq ?_
  simp [siteOneNorm, Nat.cast_natAbs]

/-- All moments of `K_R` in units of `R`. -/
theorem exists_kernel_moment (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    ∑' x : Site, ENNReal.ofReal (smoothingKernel R x) * ENNReal.ofReal (siteNorm x ^ k) ≤ ENNReal.ofReal (C * R ^ k) := by
  refine ⟨k.factorial * (8 * Real.exp 6), by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hK (x : Site) : 0 ≤ smoothingKernel R x := Kernels.heatKernel_nonneg (sq_nonneg R) x
  have h0 : 0 ≤ (k.factorial : ℝ) * R ^ k := by positivity
  have h1 (x : Site) : siteNorm x ^ k ≤ k.factorial * R ^ k * ∑ s : Fin 3 → Bool, Cutoff.expWeight (signs R s) x := by
    have h2 := Real.pow_div_factorial_le_exp (siteNorm x / R) (div_nonneg (norm_nonneg _) hR0.le) k
    have h3 := h2.trans (exp_norm_le hR0 x)
    rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h3
    linarith
  have hs := hasSum_sum fun (s : Fin 3 → Bool) (_ : s ∈ univ) => Cutoff.hasSum_heatKernel_mul_expWeight (sq_nonneg R) (signs R s)
  have hs2 := hs.mul_left ((k.factorial : ℝ) * R ^ k)
  have h4 (x : Site) : 0 ≤ (k.factorial : ℝ) * R ^ k * ∑ s : Fin 3 → Bool, heatKernel (R ^ 2) x * Cutoff.expWeight (signs R s) x :=
    mul_nonneg h0 (sum_nonneg fun s _ => mul_nonneg (hK x) (Cutoff.expWeight_nonneg _ _))
  calc _ ≤ ∑' x : Site, ENNReal.ofReal ((k.factorial : ℝ) * R ^ k * ∑ s : Fin 3 → Bool, heatKernel (R ^ 2) x * Cutoff.expWeight (signs R s) x) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [← ENNReal.ofReal_mul (hK x)]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (h1 x) (hK x)).trans_eq ?_)
        rw [← mul_sum, smoothingKernel]
        ring
    _ = ENNReal.ofReal ((k.factorial : ℝ) * R ^ k * ∑ s : Fin 3 → Bool, Real.exp (R ^ 2 * Cutoff.expRate (signs R s))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg h4 hs2.summable, hs2.tsum_eq]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin 3 → Bool))) => Real.exp_le_exp.2 (rate_le hR s)
        rw [sum_const, card_univ, nsmul_eq_mul] at h5
        have h6 : ((Fintype.card (Fin 3 → Bool) : ℕ) : ℝ) = 8 := by simp
        rw [h6] at h5
        calc _ ≤ (k.factorial : ℝ) * R ^ k * (8 * Real.exp 6) := mul_le_mul_of_nonneg_left h5 h0
          _ = _ := by ring

end Phi44Eps.Proofs.Present

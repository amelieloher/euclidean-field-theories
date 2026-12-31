module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Bounds
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.PacketWave.LatticeSums
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential moments of `J_R`

The target is `interactionDecay` (`paper/phi44eps.tex`, line 974). Off the diagonal `J_R` contains the heat times `t < R² ≤ M` only, and for these
`p_t(x) ≤ ∏ₖ t^{|x_k|}/|x_k|! ≤ t ∏ₖ M^{|x_k|}/|x_k|!` if `x ≠ 0` and `M ≥ 1`. The factor `t` makes the time integral converge at `0`, and the products, also with the weight `e^{a|x|}`,
have a finite sum over `ℤ³`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Interaction

private theorem summable_pow_div_factorial_int {K : ℝ} : Summable fun n : ℤ => K ^ n.natAbs / n.natAbs.factorial := by
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_pow_div_factorial K

private theorem prod_pow_natAbs (K : ℝ) (x : Site) : ∏ k, K ^ (x k).natAbs = K ^ siteOneNorm x := by
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

private theorem siteOneNorm_ne_zero {x : Site} (hx : x ≠ 0) : siteOneNorm x ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  intro h
  exact hk (Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp h k (Finset.mem_univ k)))

/-- For bounded times and `x ≠ 0` the heat kernel is at most `t` times a product that decays faster than any exponential. -/
private theorem heatKernel_le_mul_prod {M t : ℝ} (hM : 1 ≤ M) (ht : 0 < t) (htM : t ≤ M) {x : Site} (hx : x ≠ 0) :
    heatKernel t x ≤ t * ∏ k, M ^ (x k).natAbs / (x k).natAbs.factorial := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h1 : heatKernel t x ≤ ∏ k, t ^ (x k).natAbs / (x k).natAbs.factorial := by
    rw [heatKernelProduct t x]
    exact Finset.prod_le_prod₀ (fun j _ => HeatLine.lineHeatKernel_nonneg ht.le _) fun j _ => lineHeatKernelBounds.2.2 t ht.le (x j)
  have h2 : t ^ siteOneNorm x ≤ t * M ^ siteOneNorm x := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (siteOneNorm_ne_zero hx)
    rw [hm, Nat.succ_eq_add_one, pow_succ' t]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    exact (pow_le_pow_left₀ ht.le htM m).trans (pow_le_pow_right₀ hM m.le_succ)
  refine h1.trans ?_
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, prod_pow_natAbs, prod_pow_natAbs, ← mul_div_assoc]
  gcongr

/-- The time integral up to `M`, uniformly in the exponent. -/
private theorem integral_rpow_le {M β r : ℝ} (hM : 1 ≤ M) (h0 : 0 ≤ β) (h1 : β ≤ 4 / 5) (hr : r ≤ M) :
    IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 r) ∧ ∫ t in Ioc 0 r, t ^ (-β) ≤ 5 * M := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hi : IntegrableOn (fun t : ℝ => t ^ (-β)) (Ioc 0 M) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM0).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine ⟨hi.mono_set (Ioc_subset_Ioc_right hr), ?_⟩
  have hle : ∫ t in Ioc 0 r, t ^ (-β) ≤ ∫ t in Ioc 0 M, t ^ (-β) :=
    setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => Real.rpow_nonneg ht.1.le _))
      (Ioc_subset_Ioc_right hr).eventuallyLE
  refine hle.trans ?_
  rw [← intervalIntegral.integral_of_le hM0, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    div_le_iff₀ (by linarith)]
  have hp : M ^ (-β + 1) ≤ M := by
    conv_rhs => rw [← Real.rpow_one M]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  nlinarith

end Interaction

open Interaction

/-- **Exponential moments of `J_R`** (`Phi44Eps.InteractionDecay.Stmt`, line 974). -/
theorem interactionDecay : Phi44Eps.InteractionDecay.Stmt := by
  intro a₁ R₁
  obtain ⟨C₀, hC₀, hsub⟩ := exists_subordConst_le
  set M : ℝ := 1 + R₁ ^ 2 with hMdef
  have hM : 1 ≤ M := by rw [hMdef]; linarith [sq_nonneg R₁]
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  set K : ℝ := M * Real.exp |a₁| with hK
  have hK0 : 0 ≤ K := by positivity
  set g : ℤ → ℝ := fun n => K ^ n.natAbs / n.natAbs.factorial with hg
  obtain ⟨hs, hle⟩ := PacketWave.summable_and_tsum_prod_le (g := g) (fun n => by positivity) summable_pow_div_factorial_int
  refine ⟨C₀ * (5 * M) * (∑' n, g n) ^ 3, fun ε hε lam a R ha hR hRR => ?_⟩
  have hterm (x : Site) : 0 ≤ (if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x * Real.exp (a * siteNorm x)) ∧
      (if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x * Real.exp (a * siteNorm x)) ≤ C₀ * (5 * M) * ∏ k, g (x k) := by
    have hprod : 0 ≤ ∏ k, g (x k) := Finset.prod_nonneg fun k _ => by positivity
    by_cases hx : x = 0
    · simp only [hx, ite_true, le_refl, true_and]
      rw [hx] at hprod
      positivity
    simp only [hx, ite_false]
    rw [interactionKernel_eq_integral hε lam hx]
    set β := alphaExp ε / 2 with hβ
    have hβ0 : 0 ≤ β := by rw [hβ, alphaExp]; linarith [hε.1]
    have hβ1 : β ≤ 4 / 5 := by rw [hβ, alphaExp]; linarith [hε.2]
    have hRM : R ^ 2 ≤ M := by rw [hMdef]; linarith [pow_le_pow_left₀ hR.le hRR 2]
    set P : ℝ := ∏ k, M ^ (x k).natAbs / ((x k).natAbs.factorial : ℝ) with hP
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun k _ => by positivity
    obtain ⟨hi, hI⟩ := integral_rpow_le hM hβ0 hβ1 hRM
    have hint := (((kernelRowSums ε hε).2.1 x hx).1).mono_set (Ioc_subset_Ioi_self : Ioc 0 (R ^ 2) ⊆ Ioi 0)
    have h0 : 0 ≤ ∫ t in Ioc 0 (R ^ 2), heatKernel t x * t ^ (-1 - β) := setIntegral_nonneg measurableSet_Ioc fun t ht =>
      mul_nonneg (Kernels.heatKernel_nonneg ht.1.le x) (Real.rpow_nonneg ht.1.le _)
    have h1 : ∫ t in Ioc 0 (R ^ 2), heatKernel t x * t ^ (-1 - β) ≤ P * (5 * M) := by
      refine (setIntegral_mono_on hint (hi.const_mul P) measurableSet_Ioc fun t ht => ?_).trans ?_
      · calc heatKernel t x * t ^ (-1 - β) ≤ t * P * t ^ (-1 - β) :=
              mul_le_mul_of_nonneg_right (heatKernel_le_mul_prod hM ht.1 (ht.2.trans hRM) hx) (Real.rpow_nonneg ht.1.le _)
          _ = P * t ^ (-β) := by
              rw [show -β = 1 + (-1 - β) by ring, Real.rpow_add ht.1, Real.rpow_one]
              ring
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hI hP0
    have h2 : P * Real.exp (a * siteNorm x) ≤ ∏ k, g (x k) := by
      have he : Real.exp (a * siteNorm x) ≤ Real.exp |a₁| ^ siteOneNorm x := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hn : 0 ≤ siteNorm x := norm_nonneg _
        calc a * siteNorm x ≤ |a₁| * siteNorm x := mul_le_mul_of_nonneg_right (ha.trans (le_abs_self _)) hn
          _ ≤ |a₁| * siteOneNorm x := mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_siteOneNorm x) (abs_nonneg _)
          _ = _ := mul_comm _ _
      refine (mul_le_mul_of_nonneg_left he hP0).trans (le_of_eq ?_)
      rw [← prod_pow_natAbs, hP, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [hg, hK, mul_pow]
      ring
    have hc := (subordConst_pos hε).le
    refine ⟨by positivity, ?_⟩
    calc subordConst ε * (∫ t in Ioc 0 (R ^ 2), heatKernel t x * t ^ (-1 - β)) * Real.exp (a * siteNorm x)
        ≤ C₀ * (P * (5 * M)) * Real.exp (a * siteNorm x) := by
          gcongr
          exact hsub ε hε
      _ = C₀ * (5 * M) * (P * Real.exp (a * siteNorm x)) := by ring
      _ ≤ _ := by gcongr
  have hsum := Summable.of_nonneg_of_le (fun x => (hterm x).1) (fun x => (hterm x).2) (hs.mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum (fun x => (hterm x).2) (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end Phi44Eps.Proofs

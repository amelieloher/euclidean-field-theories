module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral

/-!
# Pointwise size of the cubic field

The first inequality of e.lower.usize (paper line 8860) uses the
order-seven kernel estimate from Lemma 20.5 and Definition 9.2.
-/

public section

open Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerSmoothing

open LowerKernel

private theorem abs_conv_amplitude (B : LowerBlock) {t : ℝ} (hr : 0 < B.len t)
    (k : B.Fld) (x : TorusSite B.N) :
    |(B.mat (B.symF t) *ᵥ k) x| ≤
      wsum (B.len t) 1 (B.fKer t) * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x) := by
  have hsym (y : TorusSite B.N) : B.fKer t (x - y) = B.fKer t (y - x) := by
    rw [← neg_sub y x]
    exact ((torusFunctionalCalculus B.N).2.2.1 (B.symF t)).2 (y - x)
  have hsum : ∑ y, B.fKer t (x - y) * k y = ∑ y, B.fKer t y * k (y + x) := by
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    apply sum_congr rfl
    intro y _
    change B.fKer t (x - (y + x)) * k (y + x) = B.fKer t y * k (y + x)
    rw [hsym, add_sub_cancel_right]
  have hρ : 0 ≤ torusSourceAmplitude B.N B.ε (B.len t) x k :=
    amplitudeFrom_nonneg hr (fun _ => norm_nonneg _)
  have hvalue (y : TorusSite B.N) : |k (y + x)| ≤ B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x * wt (B.len t) y := by
    have h := abs_le_amplitudeFrom (ε := B.ε) (h := k) (ρ := fun z => torusNorm (z - x)) hr
      (fun _ => norm_nonneg _) (Set.finite_range _).bddAbove (y + x)
    rw [add_sub_cancel_right] at h
    change |k (y + x)| ≤ _ at h
    refine h.trans ?_
    change torusSourceAmplitude B.N B.ε (B.len t) x k * B.len t ^ (-((3 + B.α) / 2)) * wt (B.len t) y ≤ _
    rw [mul_comm (torusSourceAmplitude _ _ _ _ _) ]
    apply mul_le_mul_of_nonneg_right _ (wt_pos hr y).le
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
    unfold LowerBlock.ρ
    linarith
  change |∑ y, B.fKer t (x - y) * k y| ≤ _
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [wsum, sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul, pow_one]
  calc _ ≤ |B.fKer t y| * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x * wt (B.len t) y) :=
      mul_le_mul_of_nonneg_left (hvalue y) (abs_nonneg _)
    _ = _ := by ring

/-- The pointwise bound on `u_t` in e.lower.usize, independent of the coupling. -/
theorem lowerUSize : ForLowerLengths fun C B => ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) x,
    |B.u t k x| ≤ B.Ξ ^ C * B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x := by
  obtain ⟨C, hC, h⟩ := lowerKernels 7 0
  obtain ⟨m, _, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (64 * M) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨C + n, by positivity, fun c hc => ?_⟩
  obtain ⟨εstar, hεstar, h⟩ := h c hc
  refine ⟨min (min εstar (1 / 5)) (2 ^ (-c⁻¹)), by positivity, ?_⟩
  intro B hBc hε hεs hlast hN t ht k x
  have hε1 : B.ε ≤ 1 / 5 := (hεs.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hα : 3 / 2 ≤ B.α ∧ B.α ≤ 8 / 5 := by unfold LowerBlock.α alphaExp; constructor <;> linarith
  have hΞ : 2 ≤ B.Ξ := by
    have he : ((2 : ℝ) ^ (-c⁻¹)) ^ (-c) = 2 := by
      rw [← Real.rpow_mul zero_le_two, neg_mul_neg, inv_mul_cancel₀ hc.1.ne', Real.rpow_one]
    rw [LowerBlock.Ξ, hBc]
    exact he.symm.le.trans (Real.rpow_le_rpow_of_nonpos hε (hεs.le.trans (min_le_right _ _)) (by linarith [hc.1]))
  have hΞ0 : 0 < B.Ξ := by linarith
  have hr₀ : 0 < B.r₀ := pos_of_mul_pos_left (one_pos.trans_le hlast) (Real.exp_pos _).le
  have hrt : 1 ≤ B.len t := hlast.trans (len_anti hr₀ ht.2)
  have hr := one_pos.trans_le hrt
  have hpoint := (h B hBc hε (hεs.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hlast hN t t ht.1 le_rfl ht.2).1
  have hf : wsum (B.len t) 1 (B.fKer t) ≤ 64 * B.Ξ ^ C := by
    have h1 := wsum_le_of_abs_le hrt 1 (f := B.fKer t) (B := B.Ξ ^ C * B.len t ^ (-3 : ℝ)) (by positivity) (fun y => by
      have hy := hpoint y
      have hgrad : 0 ≤ B.len t * B.gradAt (B.kKer t) y := mul_nonneg hr.le (Real.sqrt_nonneg _)
      have hy' : |B.fKer t y| ≤ B.Ξ ^ C * B.len t ^ (-3 : ℝ) / (1 + torusNorm y / B.len t) ^ (7 : ℕ) := by
        linarith only [hy, abs_nonneg (B.kKer t y), hgrad]
      simpa only [wt, div_eq_mul_inv] using hy')
    refine h1.trans_eq ?_
    rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
    field_simp
  have hΓmem : 1 - B.α / 2 ∈ Set.Icc (1 / 5 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hΓpos : 0 < Real.Gamma (1 - B.α / 2) := Real.Gamma_pos_of_pos (by linarith [hΓmem.1])
  have hd : (B.d t)⁻¹ = Real.Gamma (1 - B.α / 2) * B.len t ^ B.α := by
    unfold LowerBlock.d cutMass LowerBlock.α
    rw [Real.rpow_neg hr.le, inv_div, div_inv_eq_mul]
  have hdpos : 0 ≤ (B.d t)⁻¹ := by rw [hd]; positivity
  have hρ : 0 ≤ B.ρ t k x := by
    unfold LowerBlock.ρ torusSourceAmplitude
    have := amplitudeFrom_nonneg (ε := B.ε) (h := k) (ρ := fun z => torusNorm (z - x)) hr (fun _ => norm_nonneg _)
    linarith
  have hpow : B.len t ^ B.α * B.len t ^ (-((3 + B.α) / 2)) = B.len t ^ (-((3 - B.α) / 2)) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have habs : 64 * M * B.Ξ ^ C ≤ B.Ξ ^ (C + n) := by
    rw [Real.rpow_add hΞ0, Real.rpow_natCast]
    have hp : (64 * M : ℝ) ≤ B.Ξ ^ n := hn.le.trans (pow_le_pow_left₀ (by norm_num) hΞ n)
    calc _ ≤ B.Ξ ^ n * B.Ξ ^ C := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hΞ0.le _)
      _ = _ := mul_comm _ _
  change |(B.d t)⁻¹ * (B.mat (B.symF t) *ᵥ k) x| ≤ _
  rw [abs_mul, abs_of_nonneg hdpos]
  calc _ ≤ (B.d t)⁻¹ * (wsum (B.len t) 1 (B.fKer t) * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x)) :=
      mul_le_mul_of_nonneg_left (abs_conv_amplitude B hr k x) hdpos
    _ ≤ (B.d t)⁻¹ * (64 * B.Ξ ^ C * (B.len t ^ (-((3 + B.α) / 2)) * B.ρ t k x)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) hdpos
    _ = Real.Gamma (1 - B.α / 2) * 64 * B.Ξ ^ C * (B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x) := by
      rw [hd, ← hpow]
      ring
    _ ≤ (64 * M * B.Ξ ^ C) * (B.len t ^ (-((3 - B.α) / 2)) * B.ρ t k x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mul_comm (64 : ℝ) M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΓ _ hΓmem).2 (by norm_num)) (Real.rpow_nonneg hΞ0.le _)
    _ ≤ _ := by
      rw [mul_assoc (B.Ξ ^ (C + n))]
      exact mul_le_mul_of_nonneg_right habs (by positivity)

end Phi44Eps.Proofs.LowerSmoothing

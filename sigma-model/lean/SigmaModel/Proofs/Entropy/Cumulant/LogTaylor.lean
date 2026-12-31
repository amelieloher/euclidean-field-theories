module

public import SigmaModel.Proofs.Entropy.Cumulant.LogDerivative
public import SigmaModel.Proofs.Entropy.Cumulant.Taylor
public import SigmaModel.Proofs.Entropy.Cumulant.PartitionAlgebra

/-!
# Uniform logarithmic Taylor bound
P2:L5362–5368, for a finite Taylor polynomial with bounded input moments.
-/

public section

open Finset Set
open SigmaModel.Bg.Cumulants

namespace SigmaModel.EntropyCumulant

private theorem moment_log_deriv_zero {N k : ℕ} (a : ℕ → ℝ) (h₀ : a 0 = 1)
    (hk : 0 < k) (hkN : k ≤ N) :
    iteratedDeriv k (fun r => Real.log (momentTaylor N a r)) 0 =
      subsetCumulant (fun B : Finset (Fin k) => a B.card) univ := by
  rw [iteratedDeriv_log_partition (momentTaylor_smooth N a) k hk
    (by simp [momentTaylor_zero, h₀])]
  congr 1
  funext B
  rw [momentTaylor_deriv_zero a (by
    have h := card_le_univ (s := B)
    simp at h
    omega), momentTaylor_zero, h₀, div_one]

private theorem moment_log_deriv_bound {N k : ℕ} (a : ℕ → ℝ) (h₀ : a 0 = 1)
    (ha : ∀ j ≤ N, |a j| ≤ 2) (hk : 0 < k)
    {r : ℝ} (hr : |r| ≤ 1 / (4 * (N + 1 : ℝ))) :
    |iteratedDeriv k (fun x => Real.log (momentTaylor N a x)) r| ≤
      partitionBudget k (4 * (N + 1 : ℝ) * (N + 1 : ℝ) ^ k) := by
  have hp := momentTaylor_pos h₀ ha hr
  have hp' : 0 < momentTaylor N a r := by linarith
  have hr₁ : |r| ≤ 1 := hr.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [iteratedDeriv_log_partition (momentTaylor_smooth N a) k hk hp'.ne']
  apply subsetCumulant_bound k _
  intro B
  rw [abs_div, abs_of_pos hp']
  apply (div_le_iff₀ hp').mpr
  have hB : B.card ≤ k := by simpa using card_le_univ (s := B)
  have hD := momentTaylor_deriv_bound ha (k := B.card) hr₁
  have hpow : (N + 1 : ℝ) ^ B.card ≤ (N + 1 : ℝ) ^ k :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) hB
  calc
    _ ≤ (N + 1 : ℝ) * (2 * (N + 1 : ℝ) ^ k) := by
      exact hD.trans (by gcongr)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 4 * (N + 1 : ℝ) * (N + 1 : ℝ) ^ k by positivity)
      linarith

/-- Uniform one-sided Taylor estimate on a common short positive interval. -/
theorem log_momentTaylor_lower (m N : ℕ) (hmN : m ≤ N) (a : ℕ → ℝ)
    (h₀ : a 0 = 1) (ha : ∀ j ≤ N, |a j| ≤ 2)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / (4 * (N + 1 : ℝ))) :
    (∑ k ∈ Icc 1 m,
      subsetCumulant (fun B : Finset (Fin k) => a B.card) univ *
        r ^ k / (k.factorial : ℝ)) -
      partitionBudget (m + 1) (4 * (N + 1 : ℝ) * (N + 1 : ℝ) ^ (m + 1)) *
        r ^ (m + 1) ≤ Real.log (momentTaylor N a r) := by
  let f := fun x => Real.log (momentTaylor N a x)
  have hs (x : ℝ) (hx : x ∈ uIcc 0 r) : ContDiffAt ℝ (m + 1 : ℕ) f x := by
    rw [uIcc_of_le hr.le] at hx
    have hp := momentTaylor_pos h₀ ha (r := x)
      (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hr')
    exact (Real.contDiffAt_log.mpr (by linarith : momentTaylor N a x ≠ 0)).comp x
      ((momentTaylor_smooth N a).contDiffAt.of_le (by simp))
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (n := m) (x₀ := 0) (x := r) hr.ne
    (by exact_mod_cast fun x hx => (hs x hx).contDiffWithinAt)
  have ht := taylor_zero_eq_sum (uniqueDiffOn_uIcc hr.ne) (by simp)
    ((hs 0 (by simp)).of_le (by exact_mod_cast Nat.le_succ m)) r
  rw [ht, sub_zero] at he
  have hsum : (∑ k ∈ range (m + 1), iteratedDeriv k f 0 * r ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ Icc 1 m, subsetCumulant (fun B : Finset (Fin k) => a B.card) univ *
        r ^ k / (k.factorial : ℝ) := by
    have hI : (range (m + 1)).erase 0 = Finset.Icc 1 m := by
      ext k
      simp
      omega
    rw [← sum_erase_add _ _ (by simp : 0 ∈ range (m + 1)), hI]
    simp only [iteratedDeriv_zero, f, momentTaylor_zero, h₀, Real.log_one, zero_mul,
      zero_div, add_zero]
    apply sum_congr rfl
    intro k hk
    rw [moment_log_deriv_zero a h₀ (mem_Icc.mp hk).1 ((mem_Icc.mp hk).2.trans hmN)]
  rw [hsum] at he
  rw [uIoo_of_lt hr] at hz
  have hd := moment_log_deriv_bound a h₀ ha (k := m + 1) (by omega)
    (r := z) (by rw [abs_of_nonneg hz.1.le]; exact hz.2.le.trans hr')
  let C := partitionBudget (m + 1) (4 * (N + 1 : ℝ) * (N + 1 : ℝ) ^ (m + 1))
  have hC : 0 ≤ C := partitionBudget_nonneg _ (by positivity)
  have hfac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hrem : - (C * r ^ (m + 1)) ≤
      iteratedDeriv (m + 1) f z * r ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h₁ : -C ≤ iteratedDeriv (m + 1) f z := (abs_le.mp hd).1
    have h₂ := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hr.le (m + 1))
    have h₃ := mul_le_mul_of_nonpos_left hfac (show -(C * r ^ (m + 1)) ≤ 0 by
          exact neg_nonpos.mpr (mul_nonneg hC (pow_nonneg hr.le _)))
    linarith
  change _ - C * r ^ (m + 1) ≤ f r
  linarith

end SigmaModel.EntropyCumulant

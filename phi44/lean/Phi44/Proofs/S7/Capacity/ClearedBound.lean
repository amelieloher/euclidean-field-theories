module

public import Phi44.Proofs.S7.Ref.ClearedSymbol
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bound for the cleared reference denominator

Paper lines 665–669 and 1062. The uniform upper bound for the cleared
denominator gives the lower bound for the noncentral precision aliases.
This repeats the estimate whose declaration is private in the reference proof.
-/

open Filter Metric Complex
open scoped BigOperators

namespace Phi44.Proofs

public theorem cap_centered_alias_bound {s : ℕ} {k : Site} (hk : k ∈ centredBlock s) (j : Fin 4) :
    2 * (k j).natAbs + 1 ≤ s := by
  have hj := (Fintype.mem_piFinset.mp hk) j
  have h := (Finset.mem_filter.mp hj).2
  rw [Int.abs_eq_natAbs] at h
  omega

public theorem cap_centered_alias_noncentral_ge {k : Site} (hk : k ≠ 0) :
    1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ |(k j : ℝ)| by exact_mod_cast Int.one_le_abs hj) 2
  rw [one_pow, sq_abs] at h
  exact h.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ _))

@[expose] public noncomputable def cap_aliasWeightSq (k : ℤ) : ℝ := ((max 1 |(k : ℝ)|) ^ 2)⁻¹

public theorem cap_aliasWeightSq_nonneg (k : ℤ) : 0 ≤ cap_aliasWeightSq k :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem cap_aliasWeightSq_summable : Summable cap_aliasWeightSq := by
  let f (k : ℤ) := if k = 0 then (1 : ℝ) else 0
  have hf : Summable f := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  refine (h.add hf).congr ?_
  intro k
  by_cases hk : k = 0
  · simp [cap_aliasWeightSq, f, hk]
  · have hh : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    simp only [cap_aliasWeightSq, max_eq_right hh, sq_abs, f, hk, ite_false, add_zero, one_div]

public theorem cap_centered_alias_sq_sum_le (s : ℕ) :
    ∑ k ∈ (centredBlock s).erase 0, ∏ j, cap_aliasWeightSq (k j) ≤
      (∑' n, cap_aliasWeightSq n) ^ 4 := by
  classical
  calc
    _ ≤ ∑ k ∈ centredBlock s, ∏ j, cap_aliasWeightSq (k j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => cap_aliasWeightSq_nonneg _)
    _ = ∏ _j : Fin 4, ∑ n ∈ (Finset.Icc (-(s : ℤ)) s).filter fun z => 2 * |z| < (s : ℤ),
           cap_aliasWeightSq n := by
      rw [centredBlock, Finset.sum_prod_piFinset]
    _ ≤ ∏ _j : Fin 4, ∑' n, cap_aliasWeightSq n :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => cap_aliasWeightSq_nonneg _)
        (fun _ _ => cap_aliasWeightSq_summable.sum_le_tsum _ (fun n _ => cap_aliasWeightSq_nonneg n))
    _ = _ := by simp

public theorem cap_complexAliasWeight_sq_norm_le {s : ℕ} [NeZero s] (hs : Odd s)
    {q : Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi)
    (hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256)
    {k : Site} (hk : ∀ j, 2 * (k j).natAbs + 1 ≤ s) :
    ‖complexAliasWeight s q k ^ 2‖ ≤
      (4 + Real.exp 1) ^ 8 * ∏ j, cap_aliasWeightSq (k j) := by
  let A := (4 + Real.exp 1)
  have hc : A ^ 8 = ∏ _ : Fin 4, A ^ 2 := by simp; ring
  rw [norm_pow, complexAliasWeight, norm_prod, ← Finset.prod_pow, hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro j _
  have h := pow_le_pow_left₀ (norm_nonneg _) (complexAliasFactor_alias_norm_le hs hx hq hk j) 2
  change _ ≤ A ^ 2 * cap_aliasWeightSq (k j)
  simpa only [div_eq_mul_inv, mul_pow, inv_pow, A, cap_aliasWeightSq] using h

public theorem capacity_clearedReferenceDenom_norm_le :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s], Odd s → ∀ τ ∈ Set.Icc (0 : ℝ) 2,
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) →
      ∀ (q : Fin 4 → ℂ), (∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) →
      ∀ (ν₀ t₀ : ℝ), ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2 → t₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (ν t : ℂ), ‖ν - (ν₀ : ℂ)‖ ≤ 1 / 256 → ‖t - (t₀ : ℂ)‖ ≤ 1 / 256 →
        ‖clearedReferenceDenom s τ ν t q‖ ≤ B := by
  let A := (4 + Real.exp 1) ^ 8
  let L := (∑' n, cap_aliasWeightSq n) ^ 4
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 ≤ L := pow_nonneg (tsum_nonneg cap_aliasWeightSq_nonneg) _
  refine ⟨1200 + 2 * A + 1200 * A * L, by positivity, ?_⟩
  intro s _ hs τ hτ x hx q hq ν₀ t₀ hν₀ ht₀ ν t hν ht
  have hc := complexAliasDenominator_zero_norm_le (s := s) hx hq hν₀ ht₀ hν ht
  have hb (k : Site) : ‖complexAliasSmoothing s q k‖ ≤ 2 :=
    complexAlias_smoothing_norm_le hq k
  have hf0 : ‖complexAliasWeight s q 0 ^ 2‖ ≤ A := by
    have hh := cap_complexAliasWeight_sq_norm_le hs hx hq (k := 0)
      (fun j => by simpa using Nat.succ_le_of_lt (NeZero.pos s))
    simpa [cap_aliasWeightSq, A] using hh
  have hτ' : ‖(τ : ℂ)‖ ≤ 2 := by
    rw [norm_real, Real.norm_of_nonneg hτ.1]
    exact hτ.2
  have hterm (k : Site) (hk : k ∈ (centredBlock s).erase 0) :
      ‖complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k‖ ≤
        (1200 * A) * ∏ j, cap_aliasWeightSq (k j) := by
    have hkc := cap_centered_alias_bound (Finset.mem_of_mem_erase hk)
    have hk0 := Finset.ne_of_mem_erase hk
    have hqk : 1 ≤ ‖complexAliasDenominator s ν t q k‖ :=
      (cap_centered_alias_noncentral_ge hk0).trans
        ((complexAliasDenominator_re_ge hx hq hkc hk0 hν₀ ht₀ hν ht).trans (re_le_norm _))
    rw [norm_div, norm_mul, norm_mul]
    have hmul := mul_le_mul (mul_le_mul (hb k) (cap_complexAliasWeight_sq_norm_le hs hx hq hkc)
      (norm_nonneg _) (by norm_num)) hc (norm_nonneg _) (by
        exact mul_nonneg (by norm_num) (mul_nonneg hA.le (Finset.prod_nonneg fun _ _ => cap_aliasWeightSq_nonneg _)))
    refine (div_le_self (by positivity) hqk).trans (hmul.trans_eq ?_)
    change 2 * (A * _) * 600 = _
    ring
  have hsum : ‖∑ k ∈ (centredBlock s).erase 0,
      complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k‖ ≤ 1200 * A * L := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cap_centered_alias_sq_sum_le s) (by positivity)
  unfold clearedReferenceDenom
  refine (norm_add_le ..).trans (add_le_add ?_ hsum)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  have hτq : ‖(τ : ℂ)‖ * ‖complexAliasDenominator s ν t q 0‖ ≤ 1200 := by
    have hh := mul_le_mul hτ' hc (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at hh ⊢
    exact hh
  exact add_le_add hτq (mul_le_mul (hb 0) hf0 (norm_nonneg _) (by norm_num))

end Phi44.Proofs

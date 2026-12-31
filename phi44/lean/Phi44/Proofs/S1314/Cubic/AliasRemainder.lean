module

public import Phi44.Proofs.S1314.Cubic.CentralAlias
import Phi44.Proofs.S7.Ref.StripPrecision
import Mathlib.Analysis.PSeries

/-!
# Uniform bound on the noncentral aliases

On the centered real momentum chart all noncentral denominators
are bounded below. The squares of their profile factors are summable
over the integer alias labels, independently of the block width.
-/

open Finset Complex

namespace Phi44.Proofs

private noncomputable def cubicAliasWeight (k : ℤ) : ℝ := ((max 1 |(k : ℝ)|) ^ 2)⁻¹

private theorem cubic_aliasWeight_nonneg (k : ℤ) : 0 ≤ cubicAliasWeight k :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem cubic_aliasWeight_summable : Summable cubicAliasWeight := by
  let f (k : ℤ) := if k = 0 then (1 : ℝ) else 0
  have hf : Summable f := (hasSum_ite_eq 0 (1 : ℝ)).summable
  have h := (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  refine (h.add hf).congr ?_
  intro k
  by_cases hk : k = 0
  · simp [cubicAliasWeight, f, hk]
  · have hh : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    simp only [cubicAliasWeight, max_eq_right hh, sq_abs, f, hk, ite_false, add_zero, one_div]

private theorem cubic_aliasWeight_sum_le (s : ℕ) :
    ∑ k ∈ (centredBlock s).erase 0, ∏ j, cubicAliasWeight (k j) ≤
      (∑' n, cubicAliasWeight n) ^ 4 := by
  classical
  calc
    _ ≤ ∑ k ∈ centredBlock s, ∏ j, cubicAliasWeight (k j) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => prod_nonneg fun _ _ => cubic_aliasWeight_nonneg _)
    _ = ∏ _j : Fin 4, ∑ n ∈ (Icc (-(s : ℤ)) s).filter fun z => 2 * |z| < (s : ℤ),
           cubicAliasWeight n := by
      rw [centredBlock, sum_prod_piFinset]
    _ ≤ ∏ _j : Fin 4, ∑' n, cubicAliasWeight n :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => cubic_aliasWeight_nonneg _)
        (fun _ _ => cubic_aliasWeight_summable.sum_le_tsum _ (fun n _ => cubic_aliasWeight_nonneg n))
    _ = _ := by simp

private theorem cubic_aliasIndex_nonzero {k : Site} (hk : k ≠ 0) : 1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ |(k j : ℝ)| by exact_mod_cast Int.one_le_abs hj) 2
  rw [one_pow, sq_abs] at h
  exact h.trans (single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg (k i : ℝ)) (mem_univ j))

/-- The noncentral alias sum after factoring out the central
denominator remains bounded as the mass and momentum vanish. -/
public theorem cubic_noncentral_alias_bound :
    ∃ B > (0 : ℝ), ∀ (s : ℕ) [NeZero s], Odd s →
      ∀ (ν : ℝ) (t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) →
      let q (j : Fin 4) := (x j : ℂ)
      (∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s ν t q k ≠ 0) ∧
      ‖∑ k ∈ (centredBlock s).erase 0, complexAliasSmoothing s q k *
        complexAliasWeight s q k ^ 2 / complexAliasDenominator s ν t q k‖ ≤ B := by
  let A := (4 + Real.exp 1) ^ 8
  let L := (∑' n, cubicAliasWeight n) ^ 4
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 ≤ L := pow_nonneg (tsum_nonneg cubic_aliasWeight_nonneg) _
  refine ⟨1 + 2 * A * L, by positivity, ?_⟩
  intro s _ ho ν t hν ht x hx q
  have hq : ∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256 := fun j => by simp [q]
  have hD (k : Site) (hk : k ∈ (centredBlock s).erase 0) :
      1 ≤ ‖complexAliasDenominator s ν t q k‖ := by
    have hk0 := ne_of_mem_erase hk
    exact (cubic_aliasIndex_nonzero hk0).trans
      ((complexAliasDenominator_re_ge hx hq (centeredMem_bound (mem_of_mem_erase hk)) hk0 hν ht
        (by simp) (by simp)).trans (re_le_norm _))
  refine ⟨fun k hk => norm_pos_iff.mp (zero_lt_one.trans_le (hD k hk)), ?_⟩
  have hB (k : Site) : ‖complexAliasSmoothing s q k‖ ≤ 2 := complexAlias_smoothing_norm_le hq k
  have hW (k : Site) (hk : k ∈ (centredBlock s).erase 0) :
      ‖complexAliasWeight s q k ^ 2‖ ≤ A * ∏ j, cubicAliasWeight (k j) := by
    have hprod : A = ∏ _ : Fin 4, (4 + Real.exp 1) ^ 2 := by simp [A]; ring
    rw [norm_pow, complexAliasWeight, norm_prod, ← Finset.prod_pow, hprod, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (complexAliasFactor_alias_norm_le ho hx hq
      (centeredMem_bound (mem_of_mem_erase hk)) j) 2
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, cubicAliasWeight] using h
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ (centredBlock s).erase 0, (2 * A) * ∏ j, cubicAliasWeight (k j) := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_div, norm_mul, mul_assoc 2]
      exact (div_le_self (by positivity) (hD k hk)).trans
        (mul_le_mul (hB k) (hW k hk) (norm_nonneg _) (by norm_num))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (cubic_aliasWeight_sum_le s) (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one)

end Phi44.Proofs

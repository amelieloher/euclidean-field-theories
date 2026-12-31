module

public import Phi44.Proofs.S8a.Symbols.Aliases
import Mathlib.Analysis.PSeries

/-!
# Summing noncentral alias weights

The inverse denominator supplies two additional powers of decay in the
largest alias coordinate. Distributing this decay over the four
coordinates makes the bound in paper line 1729 summable.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs.Symbols

/-- An absolute bound on the constant in the centered block factor estimate. -/
@[expose] public noncomputable def filterConstant : ℝ := (4 + Real.exp 1) ^ 4

public theorem filter_abs_le {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) (k : Fin 4 → Fin s) :
    |aliasF s q k| ≤ filterConstant /
      ∏ j, max 1 |((signedIndex s hs k).val j : ℝ)| := by
  let a := (signedIndex s hs k).val
  have he := signed_complexWeight hs q k
  rw [← Real.norm_eq_abs, ← norm_real, ← he, complexAliasWeight, norm_prod]
  calc
    _ ≤ ∏ j : Fin 4, (4 + Real.exp 1) / max 1 |(a j : ℝ)| := by
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        complexAliasFactor_alias_norm_le hs (fun i => abs_le.mpr (hq i (Set.mem_univ _)))
          (fun i => by norm_num) (signedIndex_bound hs k) j
    _ = _ := by simp [Finset.prod_div_distrib, filterConstant, a]

private noncomputable def weight (z : ℤ) : ℝ :=
  (max 1 |(z : ℝ)| * Real.sqrt (max 1 |(z : ℝ)|))⁻¹

private theorem weight_nonneg (z : ℤ) : 0 ≤ weight z := by
  unfold weight
  positivity

private theorem weight_summable : Summable weight := by
  have h := Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)
  refine (h.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable).congr ?_
  intro z
  by_cases hz : z = 0
  · subst z
    have hh : (-(3 / 2) : ℝ) ≠ 0 := by norm_num
    simp [weight, Real.zero_rpow hh]
  · have hh : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    simp only [weight, max_eq_right hh, hz, ite_false, add_zero, Real.sqrt_eq_rpow]
    rw [Real.rpow_neg (by positivity : 0 ≤ |(z : ℝ)|)]
    congr 1
    calc
      _ = |(z : ℝ)| ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = _ := by
        rw [Real.rpow_add (by linarith only [hh]), Real.rpow_one]

private theorem weight_products (s : ℕ) :
    ∑ k ∈ centredBlock s, ∏ j, weight (k j) ≤ (∑' n, weight n) ^ 4 := by
  classical
  calc
    _ = ∏ _j : Fin 4, ∑ n ∈ (Finset.Icc (-(s : ℤ)) s).filter fun z => 2 * |z| < (s : ℤ),
           weight n := by
      rw [centredBlock, Finset.sum_prod_piFinset]
    _ ≤ ∏ _j : Fin 4, ∑' n, weight n :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => weight_nonneg _)
        (fun _ _ => weight_summable.sum_le_tsum _ (fun n _ => weight_nonneg n))
    _ = _ := by simp

private theorem sqrt_product_le {a : Site} (ha : a ≠ 0) :
    ∏ j, Real.sqrt (max 1 |(a j : ℝ)|) ≤ ∑ j, (a j : ℝ) ^ 2 := by
  let R := ∑ j, (a j : ℝ) ^ 2
  have hR : 1 ≤ R := signed_sq_ge_one ha
  have hR₀ : 0 ≤ R := by linarith only [hR]
  have hs : ∀ j, max 1 |(a j : ℝ)| ≤ Real.sqrt R := by
    intro j
    apply max_le
    · exact (Real.le_sqrt zero_le_one hR₀).mpr (by simpa only [one_pow] using hR)
    · apply (Real.le_sqrt (abs_nonneg _) hR₀).mpr
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun i => (a i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
  calc
    _ ≤ ∏ _j : Fin 4, Real.sqrt (Real.sqrt R) := by
      exact Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun j _ =>
        Real.sqrt_le_sqrt (hs j)
    _ = R := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
        Real.sq_sqrt (Real.sqrt_nonneg R), Real.sq_sqrt hR₀]

/-- A bound for the alias sum in paper line 1729. -/
public noncomputable def tailConstant : ℝ := filterConstant * (∑' n, weight n) ^ 4

public theorem filterConstant_pos : 0 < filterConstant := by
  unfold filterConstant
  positivity

public theorem tailConstant_nonneg : 0 ≤ tailConstant := by
  unfold tailConstant filterConstant
  exact mul_nonneg filterConstant_pos.le (by positivity)

public theorem noncentral_filter_sum {s : ℕ} [NeZero s] (hs : Odd s)
    {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    ∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin s), |aliasF s q k| / aliasA s ν t q k ≤ tailConstant := by
  classical
  have key (k : Fin 4 → Fin s) (hk : k ≠ 0) :
      |aliasF s q k| / aliasA s ν t q k ≤
        filterConstant * ∏ j, weight ((signedIndex s hs k).val j) := by
    let a := (signedIndex s hs k).val
    let P := ∏ j, max 1 |(a j : ℝ)|
    let S := ∏ j, Real.sqrt (max 1 |(a j : ℝ)|)
    have hP : 0 < P := Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left _ _)
    have hS : 0 < S := Finset.prod_pos fun _ _ =>
      Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
    have ha : S ≤ aliasA s ν t q k :=
      (sqrt_product_le (signedIndex_nonzero hs hk)).trans (noncentral_alias_lower hs hq hν ht hk)
    calc
      _ ≤ (filterConstant / P) / S :=
        div_le_div₀ (div_nonneg filterConstant_pos.le hP.le) (filter_abs_le hs hq k) hS ha
      _ = _ := by
        simp only [weight, Finset.prod_inv_distrib, Finset.prod_mul_distrib]
        change (filterConstant / P) / S = filterConstant * (P * S)⁻¹
        rw [div_div, div_eq_mul_inv]
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin s),
        filterConstant * ∏ j, weight ((signedIndex s hs k).val j) :=
      Finset.sum_le_sum fun k hk => key k (Finset.ne_of_mem_erase hk)
    _ ≤ ∑ k : Fin 4 → Fin s, filterConstant * ∏ j, weight ((signedIndex s hs k).val j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ =>
        mul_nonneg filterConstant_pos.le (Finset.prod_nonneg fun _ _ => weight_nonneg _)
    _ = filterConstant * ∑ k ∈ centredBlock s, ∏ j, weight (k j) := by
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ k : {k : Site // k ∈ centredBlock s}, ∏ j, weight (k.val j) :=
          (signedIndex s hs).sum_comp (fun k => ∏ j, weight (k.val j))
        _ = _ := Finset.sum_coe_sort (centredBlock s) (fun k : Site => ∏ j, weight (k j))
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_products s) filterConstant_pos.le

end Phi44.Proofs.Symbols

module

public import Phi44.Defs.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Summing the alias bound for the difference of two gradients

The factor ((1+|k|)^{3/2}) in paper line 1064 leaves a summable
majorant after multiplication by the inverse eigenvalue and the block
factors.
-/

open Finset

namespace Phi44.Proofs

private theorem capacity_int_series {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℤ => (max 1 |(n : ℝ)|) ^ (-p) := by
  let f : ℤ → ℝ := fun n => |(n : ℝ)| ^ (-p)
  have hf : Summable f := Real.summable_abs_int_rpow hp
  have he : Function.support ((fun n : ℤ => (max 1 |(n : ℝ)|) ^ (-p)) - f) ⊆ {0} := by
    intro n hn
    by_contra hn'
    have h : (1 : ℝ) ≤ |(n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show n ≠ 0 from hn')
    exact hn (by simp [f, max_eq_right h])
  have hd := (Set.finite_singleton (0 : ℤ)).subset he
  exact hf.congr_cofinite (Filter.eventually_of_mem (Filter.mem_cofinite.mpr hd) fun n hn =>
    (sub_eq_zero.mp (show (max 1 |(n : ℝ)|) ^ (-p) - f n = 0 from hn)).symm)

private theorem capacity_pi_series {p : ℝ} (hp : 1 < p) (d : ℕ) :
    Summable fun k : Fin d → ℤ => ∏ i, (max 1 |(k i : ℝ)|) ^ (-p) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have h := (capacity_int_series hp).mul_of_nonneg ih
      (fun _ => Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      (fun _ => prod_nonneg fun _ _ => Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    refine e.summable_iff.mp (h.congr ?_)
    intro z
    have he (k : Fin (d + 1)) : e z k = Fin.cons (α := fun _ => ℤ) z.1 z.2 k := rfl
    simp only [Function.comp_apply, he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Summability of the alias majorant left after the gradient difference
consumes (3/2) of the two powers from the inverse eigenvalue.
The radius here is (1+sum_i |k_i|), equivalent to (1+|k|). -/
public theorem capacity_alias_majorant_summable :
    Summable fun k : Site => ((1 + ∑ j : Fin 4, |(k j : ℝ)|) ^ (-(1 / 2) : ℝ)) *
      ∏ j, (max 1 |(k j : ℝ)|)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (capacity_pi_series (p := 9 / 8) (by norm_num) 4)
  · exact mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one
      (sum_nonneg fun j _ => abs_nonneg (k j : ℝ))) _)
      (prod_nonneg fun j _ => inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _)))
  · let m (j : Fin 4) := max 1 |(k j : ℝ)|
    let R := 1 + ∑ j : Fin 4, |(k j : ℝ)|
    have hm (j) : 0 < m j := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => abs_nonneg _)
    have hmR (j) : m j ≤ R := by
      apply max_le
      · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
      · exact (single_le_sum (fun i _ => abs_nonneg (k i : ℝ)) (mem_univ j)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hprod : R ^ (-(1 / 2) : ℝ) ≤ ∏ j, m j ^ (-(1 / 8) : ℝ) := by
      calc
        _ = ∏ _j : Fin 4, R ^ (-(1 / 8) : ℝ) := by
          rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hR.le]
          norm_num
        _ ≤ _ := prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hR.le _) (fun j _ =>
          Real.rpow_le_rpow_of_nonpos (hm j) (hmR j) (by norm_num))
    change R ^ (-(1 / 2) : ℝ) * (∏ j, (m j)⁻¹) ≤ ∏ j, m j ^ (-(9 / 8) : ℝ)
    refine (mul_le_mul_of_nonneg_right hprod (prod_nonneg fun j _ => (inv_pos.mpr (hm j)).le)).trans_eq ?_
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [← Real.rpow_neg_one, ← Real.rpow_add (hm j)]
    norm_num

end Phi44.Proofs

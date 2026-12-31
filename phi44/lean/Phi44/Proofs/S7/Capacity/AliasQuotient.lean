module

public import Phi44.Proofs.S7.Capacity.FullDenominator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An alias-invariant expression for the extension multiplier

Paper line 1060. Multiplying by the product of noncentral eigenvalues
gives a quotient invariant under reindexing all aliases. On a centered
chart the product cancels, including at a zero central eigenvalue.
-/

open Finset

namespace Phi44.Proofs

@[expose] public noncomputable def capacityOmitProduct {K : Type*} [Fintype K] [DecidableEq K]
    (L : K → ℂ) (k : K) : ℂ :=
  ∏ j, if j = k then 1 else L j

private theorem capacity_omit_product_eq {K : Type*} [Fintype K] [DecidableEq K]
    (L : K → ℂ) (k : K) :
    capacityOmitProduct L k = ∏ j ∈ Finset.univ.erase k, L j := by
  rw [capacityOmitProduct, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  simp only [ite_true, mul_one]
  exact prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj)

private theorem capacity_omit_product_mul {K : Type*} [Fintype K] [DecidableEq K]
    (L : K → ℂ) (k : K) :
    capacityOmitProduct L k * L k = ∏ j, L j := by
  rw [capacity_omit_product_eq, Finset.prod_erase_mul _ _ (Finset.mem_univ k)]

/-- Quotient with all inverse eigenvalues cleared simultaneously. -/
@[expose] public noncomputable def capacityAliasQuotient {K : Type*} [Fintype K] [DecidableEq K]
    (L f u : K → ℂ) : ℂ :=
  (∑ k, u k * f k * capacityOmitProduct L k) /
    ((∏ k, L k) + ∑ k, f k ^ 2 * capacityOmitProduct L k)

private theorem capacity_omit_product_equiv {K K' : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] (e : K ≃ K') (L : K' → ℂ) (k : K) :
    capacityOmitProduct (L ∘ e) k = capacityOmitProduct L (e k) := by
  unfold capacityOmitProduct
  rw [← e.prod_comp (fun j => if j = e k then 1 else L j)]
  simp only [Function.comp_apply, e.apply_eq_iff_eq]

/-- The extension is invariant under any permutation of the aliases. -/
public theorem capacityAliasQuotient_equiv {K K' : Type*} [Fintype K] [Fintype K']
    [DecidableEq K] [DecidableEq K'] (e : K ≃ K') (L f u : K' → ℂ) :
    capacityAliasQuotient (L ∘ e) (f ∘ e) (u ∘ e) = capacityAliasQuotient L f u := by
  unfold capacityAliasQuotient
  simp only [capacity_omit_product_equiv e, Function.comp_apply]
  rw [e.sum_comp (fun k => u k * f k * capacityOmitProduct L k),
    e.prod_comp L, e.sum_comp (fun k => f k ^ 2 * capacityOmitProduct L k)]

/-- Cancellation chooses the central alias without ever dividing by it. -/
public theorem capacityAliasQuotient_eq_cleared {K : Type*} [Fintype K] [DecidableEq K]
    (k₀ : K) (L f u : K → ℂ) (hL : ∀ k ≠ k₀, L k ≠ 0) :
    capacityAliasQuotient L f u =
      (u k₀ * f k₀ + L k₀ * ∑ k ∈ Finset.univ.erase k₀, u k * f k / L k) /
        capacityExtensionDenominator (Finset.univ.erase k₀) k₀ f L := by
  let V := capacityOmitProduct L k₀
  have hV : V ≠ 0 := by
    change capacityOmitProduct L k₀ ≠ 0
    rw [capacity_omit_product_eq]
    exact prod_ne_zero_iff.mpr fun k hk => hL k (ne_of_mem_erase hk)
  have he (k : K) (hk : k ∈ Finset.univ.erase k₀) :
      capacityOmitProduct L k = V * L k₀ / L k := by
    rw [eq_div_iff (hL k (ne_of_mem_erase hk)), capacity_omit_product_mul,
      ← capacity_omit_product_mul L k₀]
  have hsum (g : K → ℂ) :
      ∑ k, g k * capacityOmitProduct L k =
        V * (g k₀ + L k₀ * ∑ k ∈ Finset.univ.erase k₀, g k / L k) := by
    rw [← sum_erase_add _ _ (Finset.mem_univ k₀), mul_add, ← mul_assoc V, mul_sum]
    rw [add_comm]
    congr 1
    · exact mul_comm _ _
    · refine sum_congr rfl fun k hk => ?_
      rw [he k hk]
      ring
  unfold capacityAliasQuotient capacityExtensionDenominator
  rw [hsum, hsum, ← capacity_omit_product_mul L k₀]
  change V * _ / (V * L k₀ + V * _) = _
  rw [← mul_add, mul_div_mul_left _ _ hV]
  congr 1
  ring

end Phi44.Proofs

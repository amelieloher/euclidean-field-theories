module

public import Phi44.Proofs.S7b.Cumul.Local
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Products of the weights at fine centres

The sum over a centre carrying the full weight power implements the
arithmetic–geometric mean step at line 1385.
-/

open Finset

namespace Phi44.Proofs

variable {M : ℕ} [NeZero M]

public theorem cumulant_weight_nonneg (r : ℝ) {w : TorusField M} (hw : ∀ a, 0 ≤ w a)
    (u : TorusSite M) : 0 ≤ cumulantWeightAt r w u :=
  sum_nonneg fun a _ => mul_nonneg (hw a) (Real.exp_nonneg _)

private theorem prod_rpow_le_sum {l : ℕ} (hl : 1 ≤ l)
    (x σ : Fin l → ℝ) (hx : ∀ i, 0 ≤ x i) (hσ : ∀ i, 0 ≤ σ i) :
    (∏ i, x i ^ σ i) ≤ ∑ j, x j ^ (∑ i, σ i) := by
  let i₀ : Fin l := ⟨0, hl⟩
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ : Finset (Fin l)) x ⟨i₀, mem_univ _⟩
  calc
    _ ≤ ∏ i, x j ^ σ i := prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hx i) _)
      (fun i _ => Real.rpow_le_rpow (hx i) (hj' i (mem_univ i)) (hσ i))
    _ = x j ^ (∑ i, σ i) := by rw [Real.rpow_sum_of_nonneg (hx j) (fun i _ => hσ i)]
    _ ≤ _ := single_le_sum (f := fun j => x j ^ (∑ i, σ i))
      (fun i _ => Real.rpow_nonneg (hx i) _) hj

/-- Move a product of fine weight averages to a sum with one selected weight. -/
public theorem cumulant_weight_product {l : ℕ} (hl : 1 ≤ l)
    {r : ℝ} (hr : 0 < r) (w : TorusField M) (hw : ∀ a, 0 ≤ w a)
    (σ : Fin l → ℝ) (hσ : ∀ j, 0 ≤ σ j) (u : Fin l → TorusSite M) :
    (∏ j, cumulantWeightAt r (fun x => w x ^ σ j) (u j)) ≤
      max 1 (convexExpMass (r / 2)) ^ (l - 1) *
        ∑ j, cumulantWeightAt r (fun x => w x ^ (∑ i, σ i)) (u j) := by
  classical
  let K (j : Fin l) (x : TorusSite M) := Real.exp (-(r / 2) * torusDist (u j) x)
  let W (x : TorusSite M) := w x ^ (∑ i, σ i)
  let C := max 1 (convexExpMass (r / 2))
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hK (j : Fin l) (x : TorusSite M) : 0 ≤ K j x := Real.exp_nonneg _
  have hW (x : TorusSite M) : 0 ≤ W x := Real.rpow_nonneg (hw _) _
  have hsum (j : Fin l) :
      ∑ x : Fin l → TorusSite M, (∏ i, K i (x i)) * W (x j) =
        (∏ i ∈ univ.erase j, ∑ v, K i v) * cumulantWeightAt r W (u j) := by
    let T (i : Fin l) (v : TorusSite M) := if i = j then W v * K i v else K i v
    have hT (x : Fin l → TorusSite M) : (∏ i, T i (x i)) = (∏ i, K i (x i)) * W (x j) := by
      rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ (fun i => K i (x i)) (mem_univ j)]
      have hh : (∏ i ∈ univ.erase j, T i (x i)) = ∏ i ∈ univ.erase j, K i (x i) :=
        prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
      rw [hh]
      simp only [T, ite_true]
      ring
    simp only [← hT, ← Fintype.prod_sum]
    rw [← prod_erase_mul _ _ (mem_univ j)]
    congr 1
    · exact prod_congr rfl fun i hi => sum_congr rfl fun v _ => ite_eq_right (ne_of_mem_erase hi)
    · simp only [T, ite_true, cumulantWeightAt, K]
  calc
    _ = ∑ x : Fin l → TorusSite M, (∏ i, K i (x i)) * (∏ i, w (x i) ^ σ i) := by
      unfold cumulantWeightAt
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => mul_comm _ _
    _ ≤ ∑ x : Fin l → TorusSite M, (∏ i, K i (x i)) * ∑ j, W (x j) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (prod_rpow_le_sum hl _ _ (fun _ => hw _) hσ)
        (prod_nonneg fun _ _ => hK _ _)
    _ = ∑ j, (∏ i ∈ univ.erase j, ∑ v, K i v) * cumulantWeightAt r W (u j) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => hsum j
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (cumulant_weight_nonneg _ hW _)
      calc
        _ ≤ ∏ _i ∈ (univ : Finset (Fin l)).erase j, C :=
          prod_le_prod₀ (fun i _ => sum_nonneg fun v _ => hK i v) fun i _ =>
            (convex_sum_exp _ (by positivity) (u i)).trans (le_max_right _ _)
        _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

end Phi44.Proofs

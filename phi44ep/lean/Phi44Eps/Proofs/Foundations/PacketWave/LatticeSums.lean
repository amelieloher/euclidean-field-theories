module

public import Phi44Eps.Defs.Lattice
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Two sums over lattices

`∑_{n ∈ ℤ} (1 + (n/a)²)⁻¹ ≤ 8a` for `a ≥ 1`, by a telescoping series, and the sum over `ℤ³` of a product of functions of the coordinates. They give the bound
for the `ℓ¹` norm of the wave packet (`paper/phi44eps.tex`, line 5935).
-/

public section

namespace Phi44Eps.Proofs.PacketWave

private theorem inv_sq_le_telescope {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    (1 + ((n : ℝ) / a) ^ 2)⁻¹ ≤ 4 * a ^ 2 * (1 / (a + n) - 1 / (a + (n + 1 : ℕ))) := by
  have ha0 : 0 < a := by linarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : (1 + ((n : ℝ) / a) ^ 2)⁻¹ = a ^ 2 / (a ^ 2 + n ^ 2) := by field_simp
  have h2 : 4 * a ^ 2 * (1 / (a + n) - 1 / (a + (n + 1 : ℕ))) = a ^ 2 * 4 / ((a + n) * (a + n + 1)) := by
    push_cast
    field_simp
    ring
  rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (a - n)]

private theorem sum_range_inv_sq_le {a : ℝ} (ha : 1 ≤ a) (N : ℕ) : ∑ n ∈ Finset.range N, (1 + ((n : ℝ) / a) ^ 2)⁻¹ ≤ 4 * a := by
  have ha0 : 0 < a := by linarith
  refine (Finset.sum_le_sum fun n _ => inv_sq_le_telescope ha n).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n : ℕ => 1 / (a + (n : ℝ))) N]
  have h : 0 ≤ 1 / (a + (N : ℝ)) := by positivity
  calc 4 * a ^ 2 * (1 / (a + ((0 : ℕ) : ℝ)) - 1 / (a + N)) ≤ 4 * a ^ 2 * (1 / (a + ((0 : ℕ) : ℝ))) := by gcongr; linarith
    _ = 4 * a := by simp only [Nat.cast_zero, add_zero]; field_simp

/-- `∑_{n ∈ ℤ} (1 + (n/a)²)⁻¹ ≤ 8a` for `a ≥ 1`. -/
theorem summable_and_tsum_inv_sq_le {a : ℝ} (ha : 1 ≤ a) :
    Summable (fun n : ℤ => (1 + ((n : ℝ) / a) ^ 2)⁻¹) ∧ ∑' n : ℤ, (1 + ((n : ℝ) / a) ^ 2)⁻¹ ≤ 8 * a := by
  let f : ℤ → ℝ := fun n => (1 + ((n : ℝ) / a) ^ 2)⁻¹
  have h0 (n : ℕ) : 0 ≤ (1 + ((n : ℝ) / a) ^ 2)⁻¹ := by positivity
  have hs := summable_of_sum_range_le h0 (sum_range_inv_sq_le ha)
  have ht := Real.tsum_le_of_sum_range_le h0 (sum_range_inv_sq_le ha)
  have e1 : (fun n : ℕ => f n) = fun n : ℕ => (1 + ((n : ℝ) / a) ^ 2)⁻¹ := by
    funext n; simp only [f, Int.cast_natCast]
  have e2 : (fun n : ℕ => f (-n)) = fun n : ℕ => (1 + ((n : ℝ) / a) ^ 2)⁻¹ := by
    funext n; simp only [f, Int.cast_neg, Int.cast_natCast, neg_div, neg_sq]
  have h1 : Summable fun n : ℕ => f n := by rw [e1]; exact hs
  have h2 : Summable fun n : ℕ => f (-n) := by rw [e2]; exact hs
  have h3 : f 0 = 1 := by simp [f]
  refine ⟨Summable.of_nat_of_neg (f := f) h1 h2, ?_⟩
  change ∑' n : ℤ, f n ≤ 8 * a
  rw [Summable.tsum_of_nat_of_neg h1 h2, e1, e2, h3]
  linarith

/-- The sum of a product over `ℤ³`. -/
theorem summable_and_tsum_prod_le {g : ℤ → ℝ} (hg : 0 ≤ g) (hs : Summable g) :
    Summable (fun x : Site => ∏ i, g (x i)) ∧ ∑' x : Site, ∏ i, g (x i) ≤ (∑' n, g n) ^ 3 := by
  classical
  have h0 : 0 ≤ fun x : Site => ∏ i, g (x i) := fun x => Finset.prod_nonneg fun i _ => hg _
  have h (u : Finset Site) : ∑ x ∈ u, ∏ i, g (x i) ≤ (∑' n, g n) ^ 3 := by
    let t : Finset ℤ := Finset.univ.biUnion fun i : Fin 3 => u.image fun x => x i
    have hu : u ⊆ Fintype.piFinset fun _ : Fin 3 => t := fun x hx => Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hx⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hu fun x _ _ => h0 x).trans ?_
    rw [Finset.sum_prod_piFinset t fun _ => g, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hg n) (hs.sum_le_tsum t fun n _ => hg n) 3
  exact ⟨summable_of_sum_le h0 h, Real.tsum_le_of_sum_le h0 h⟩

end Phi44Eps.Proofs.PacketWave

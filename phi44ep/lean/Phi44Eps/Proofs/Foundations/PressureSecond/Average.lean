module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Order.Filter.AtTopBot.Finset
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S5.FreeState.Main
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Averages over a box of a quantity seen from its sites

Paper `paper/phi44eps.tex`, line 5360 (in the paper on tori, where no boundary occurs). Let `T` be a bounded function of the finite subsets of `ℤ³` with the limit `L` as `Λ ↑ ℤ³`. Then the mean of
`T(Q - x)` over the sites `x` of the box `Q = [-n,n]³` tends to `L`: for a site at distance more than `m` from the complement, `Q - x` contains `[-m,m]³`, and the other sites are a fraction of order `m/n`.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.PressureSecond

/-- The set `Λ - x`. -/
@[expose] def shifted (Λ : Finset Site) (x : Site) : Finset Site := Λ.map (Equiv.addRight (-x)).toEmbedding

theorem mem_shifted {Λ : Finset Site} {x y : Site} : y ∈ shifted Λ x ↔ x + y ∈ Λ := by
  rw [shifted, mem_map_equiv, Equiv.addRight_symm, neg_neg, Equiv.coe_addRight, add_comm]

private theorem mem_box {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem box_subset_shifted {m n : ℕ} {x : Site} (hx : x ∈ box n) : box m ⊆ shifted (box (n + m)) x := fun y hy => by
  rw [mem_shifted, mem_box]
  intro i
  have h1 := mem_box.1 hx i
  have h2 := mem_box.1 hy i
  simp only [Pi.add_apply]
  push_cast
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem box_subset (n m : ℕ) : box n ⊆ box (n + m) := fun x hx => mem_box.2 fun i => by
  have h1 := mem_box.1 hx i
  push_cast
  constructor <;> linarith [h1.1, h1.2, Int.natCast_nonneg m]

private theorem tendsto_ratio (m : ℕ) : Tendsto (fun n : ℕ => (#(box n) : ℝ) / #(box (n + m))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (2 * n + 1 : ℝ) / (2 * n + 1 + 2 * m)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (2 * n + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h3 := (h2.atTop_add (tendsto_const_nhds (x := (2 * m : ℝ)))).const_div_atTop (2 * m : ℝ) |>.const_sub 1
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    have : (2 * n + 1 + 2 * m : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h2 := h1.pow 3
  rw [one_pow] at h2
  refine h2.congr fun n => ?_
  rw [Pressure.card_box, Pressure.card_box, div_pow]
  push_cast
  ring_nf

/-- The averages over the boxes of a bounded function of the sets `[-n,n]³ - x` converge to its limit along the finite sets. -/
theorem tendsto_box_average {T : Finset Site → ℝ} {L B : ℝ} (hB : ∀ Λ, |T Λ| ≤ B) (hT : Tendsto T atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (#(box n) : ℝ)⁻¹ * ∑ x ∈ box n, T (shifted (box n) x)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop']
  intro η hη
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ∅)
  obtain ⟨Λ₀, hΛ₀⟩ := (Metric.tendsto_atTop.1 hT) (η / 2) (half_pos hη)
  obtain ⟨m, hm⟩ := (FreeState.tendsto_box.eventually_ge_atTop Λ₀).exists
  have h1 : Tendsto (fun n : ℕ => (B + |L|) * (1 - (#(box n) : ℝ) / #(box (n + m)))) atTop (𝓝 0) := by
    simpa using ((tendsto_ratio m).const_sub 1).const_mul (B + |L|)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hη))
  refine ⟨N + m, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + m := ⟨k - m, by omega⟩
  have hn := hN n (by omega)
  have hc : (0 : ℝ) < #(box (n + m)) := by rw [Pressure.card_box]; positivity
  have hin : ∀ x ∈ box n, |T (shifted (box (n + m)) x) - L| ≤ η / 2 := fun x hx =>
    (hΛ₀ _ (hm.trans (box_subset_shifted hx))).le
  have hout : ∀ x ∈ box (n + m) \ box n, |T (shifted (box (n + m)) x) - L| ≤ B + |L| := fun x _ => (abs_sub _ _).trans (add_le_add_left (hB _) _)
  have hsum : |∑ x ∈ box (n + m), (T (shifted (box (n + m)) x) - L)| ≤ (#(box (n + m)) - #(box n)) * (B + |L|) + #(box n) * (η / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_sdiff (box_subset n m), ← Nat.cast_sub (card_le_card (box_subset n m)), ← card_sdiff_of_subset (box_subset n m), ← nsmul_eq_mul, ← nsmul_eq_mul]
    exact add_le_add (sum_le_card_nsmul _ _ _ hout) (sum_le_card_nsmul _ _ _ hin)
  have he : (#(box (n + m)) : ℝ)⁻¹ * ∑ x ∈ box (n + m), T (shifted (box (n + m)) x) - L = (#(box (n + m)) : ℝ)⁻¹ * ∑ x ∈ box (n + m), (T (shifted (box (n + m)) x) - L) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hc.ne']
  rw [Real.dist_eq, he, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_lt_iff₀ hc]
  refine hsum.trans_lt ?_
  have h2 : (#(box n) : ℝ) ≤ #(box (n + m)) := by exact_mod_cast card_le_card (box_subset n m)
  have h3 : ((#(box (n + m)) : ℝ) - #(box n)) * (B + |L|) < #(box (n + m)) * (η / 2) := by
    have h4 := mul_lt_mul_of_pos_left hn hc
    refine lt_of_eq_of_lt ?_ h4
    field_simp
  nlinarith

end Phi44Eps.Proofs.PressureSecond

module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Families of points: two groups at a distance, and sums over all families

Paper `paper/phi44eps.tex`, line 1020. "The points `x₁,…,x_{2n}` fall into two nonempty groups with a distance of at least `r/(2n)`": of the `2n` intervals `(kr/2n, (k+1)r/2n]` one contains none of the
numbers `|x_i|`, since `|x₁| = 0`. The sum over all families is estimated by a product: `max_i |x_i|` is at least the mean of the `|x_i|`. So no count of the families is needed.

* `exists_groups`: the two groups.
* `tsum_pinned_exp_le`: `∑_x exp(-t max_i |x_i|) ≤ (∑_y exp(-(t/m)|y|))^m`.
* `tsum_exp_siteNorm_lt_top`: `∑_y e^{-t|y|} < ∞` on `ℤ³`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.FiniteSet

/-- Numbers `d_i ≥ 0`, one of them zero and one of them `r`, fall into two groups with a gap of at least `r/m`. -/
theorem exists_groups {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {i₀ i₁ : Fin m} (h0 : d i₀ = 0) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ S ≠ univ ∧ ∀ i ∈ S, ∀ j ∉ S, d i₁ / m ≤ d j - d i := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rcases (hd i₁).eq_or_lt with hr | hr
  · refine ⟨{i₀}, singleton_nonempty _, fun h => ?_, fun i hi j _ => ?_⟩
    · have := congrArg card h
      rw [card_singleton, card_univ, Fintype.card_fin] at this
      omega
    · rw [mem_singleton.1 hi, h0, ← hr, zero_div, sub_zero]
      exact hd j
  · set r := d i₁
    -- an interval without points
    have key : ∃ k < m, ∀ i, d i ≤ k * (r / m) ∨ (k + 1) * (r / m) < d i := by
      by_contra! h
      have hne : Nonempty (Fin m) := ⟨i₀⟩
      choose! F hF using h
      have hmaps : ∀ k ∈ range m, F k ∈ (univ : Finset (Fin m)).erase i₀ := fun k hk => by
        refine mem_erase.2 ⟨fun he => ?_, mem_univ _⟩
        have h1 := (hF k (mem_range.1 hk)).1
        rw [he, h0] at h1
        exact h1.not_ge (by positivity)
      obtain ⟨k, hk, l, hl, hkl, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_range]
        omega) hmaps
      have hrm : 0 < r / m := div_pos hr hm0
      have aux : ∀ k < m, ∀ l < m, F k = F l → k < l → False := fun k hk l hl he hlt => by
        have h1 := (hF k hk).2
        have h2 := (hF l hl).1
        rw [he] at h1
        have h3 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast hlt
        exact (h2.trans_le h1).not_ge (mul_le_mul_of_nonneg_right h3 hrm.le)
      rcases lt_or_gt_of_ne hkl with h | h
      · exact aux k (mem_range.1 hk) l (mem_range.1 hl) he h
      · exact aux l (mem_range.1 hl) k (mem_range.1 hk) he.symm h
    obtain ⟨k, hk, hgap⟩ := key
    refine ⟨univ.filter fun i => d i ≤ k * (r / m), ⟨i₀, by simp only [mem_filter, mem_univ, true_and, h0]; positivity⟩, fun h => ?_, fun i hi j hj => ?_⟩
    · have h1 : d i₁ ≤ k * (r / m) := (mem_filter.1 (h.symm.subset (mem_univ i₁))).2
      have h2 : (k : ℝ) < m := by exact_mod_cast hk
      have h3 : k * (r / m) < m * (r / m) := mul_lt_mul_of_pos_right h2 (div_pos hr hm0)
      rw [mul_div_cancel₀ _ hm0.ne'] at h3
      exact h3.not_ge h1
    · have h1 := (mem_filter.1 hi).2
      have h2 := (hgap j).resolve_left fun h => hj (mem_filter.2 ⟨mem_univ _, h⟩)
      linarith

/-! ### Sums over families -/

private theorem tsum_prod_fin {X : Type*} (f : X → ℝ≥0∞) (m : ℕ) : ∑' x : Fin m → X, ∏ i, f (x i) = (∑' y, f y) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => X).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

/-- The sum over all families with the first point at the origin. -/
theorem tsum_pinned_exp_le {X : Type*} [Zero X] (n : X → ℝ) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ∑' x : PinnedFamily X m, ENNReal.ofReal (Real.exp (-(t * ⨆ i, n (x.1 i)))) ≤ (∑' y, ENNReal.ofReal (Real.exp (-(t / m * n y)))) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← tsum_prod_fin]
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun x : Fin m → X => ∏ i, ENNReal.ofReal (Real.exp (-(t / m * n (x i)))))
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [sum_neg_distrib, neg_le_neg_iff, ← mul_sum]
  have h1 : ∑ i, n (x.1 i) ≤ m * ⨆ i, n (x.1 i) := by
    refine (sum_le_sum fun i _ => le_ciSup (Finite.bddAbove_range fun i => n (x.1 i)) i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc t / m * ∑ i, n (x.1 i) ≤ t / m * (m * ⨆ i, n (x.1 i)) := by gcongr
    _ = _ := by field_simp

private theorem summable_exp_abs {a : ℝ} (ha : 0 < a) : Summable fun k : ℤ => Real.exp (-(a * |(k : ℝ)|)) := by
  have h : Summable fun k : ℕ => Real.exp (k * -a) := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 ha)
  refine Summable.of_nat_of_neg (h.congr fun k => ?_) (h.congr fun k => ?_)
  · rw [Int.cast_natCast, Nat.abs_cast]
    ring_nf
  · rw [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    ring_nf

theorem tsum_exp_siteNorm_lt_top {t : ℝ} (ht : 0 < t) : ∑' y : Site, ENNReal.ofReal (Real.exp (-(t * siteNorm y))) < ⊤ := by
  have h1 : ∑' k : ℤ, ENNReal.ofReal (Real.exp (-(t / 3 * |(k : ℝ)|))) < ⊤ := (summable_exp_abs (by positivity)).tsum_ofReal_lt_top
  refine lt_of_le_of_lt ?_ (ENNReal.pow_lt_top (n := 3) h1)
  rw [← tsum_prod_fin]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [sum_neg_distrib, neg_le_neg_iff, ← mul_sum, Fin.sum_univ_three]
  have h2 := KernelBounds.abs_coord_le_siteNorm y
  have h3 : |(y 0 : ℝ)| + |(y 1 : ℝ)| + |(y 2 : ℝ)| ≤ 3 * siteNorm y := by linarith [h2 0, h2 1, h2 2]
  calc t / 3 * (|(y 0 : ℝ)| + |(y 1 : ℝ)| + |(y 2 : ℝ)|) ≤ t / 3 * (3 * siteNorm y) := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.FiniteSet

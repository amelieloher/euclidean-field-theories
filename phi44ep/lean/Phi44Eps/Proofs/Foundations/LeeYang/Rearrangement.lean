module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Decreasing order of a nonnegative summable sequence

Background F7 (`Phi44Eps.NewmanProductLimit.Stmt`): "Order `u_{k,·}` decreasingly".

* `exists_antitone_rearrangement`: an injective `σ : ℕ → ℕ` such that `u ∘ σ` decreases and `u` vanishes outside the range of `σ`. It takes the largest remaining term
  at every step. The map `σ` need not be onto: if infinitely many terms are positive, the terms that are zero are left out.
* `antitone_le_div`: a decreasing summable sequence with sum at most `B` has `u j ≤ B / (j + 1)`.
-/

public section

open Filter Finset

namespace Phi44Eps.Proofs.LeeYang

private theorem exists_largest {u : ℕ → ℝ} (h0 : ∀ j, 0 ≤ u j) (hu : Summable u) (s : Finset ℕ) : ∃ i ∉ s, ∀ j ∉ s, u j ≤ u i := by
  by_cases h : ∃ i ∉ s, 0 < u i
  · obtain ⟨i, hi, hpos⟩ := h
    have hfin : {j | u i ≤ u j}.Finite := by
      have := hu.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
      simpa only [eventually_cofinite, not_lt] using this
    obtain ⟨m, hm, hmax⟩ := (hfin.toFinset \ s).exists_max_image u ⟨i, Finset.mem_sdiff.2 ⟨hfin.mem_toFinset.2 (le_refl (u i)), hi⟩⟩
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm hmax
    refine ⟨m, hm.2, fun j hj => ?_⟩
    rcases le_total (u i) (u j) with h | h
    · exact hmax j ⟨h, hj⟩
    · exact h.trans hm.1
  · push Not at h
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
    exact ⟨i, hi, fun j hj => (h j hj).trans (h0 i)⟩

/-- A nonnegative summable sequence can be arranged in decreasing order; only terms that are zero may be left out. -/
theorem exists_antitone_rearrangement {u : ℕ → ℝ} (h0 : ∀ j, 0 ≤ u j) (hu : Summable u) :
    ∃ σ : ℕ → ℕ, Function.Injective σ ∧ Antitone (u ∘ σ) ∧ ∀ j ∉ Set.range σ, u j = 0 := by
  choose g hg hmax using exists_largest h0 hu
  let S : ℕ → Finset ℕ := fun n => Nat.rec ∅ (fun _ s => insert (g s) s) n
  have hS : ∀ n, S (n + 1) = insert (g (S n)) (S n) := fun _ => rfl
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by rw [hS]; exact subset_insert _ _
  have hmem : ∀ {m n}, m < n → g (S m) ∈ S n := fun {m n} h => hmono (Nat.succ_le_of_lt h) (by rw [hS]; exact mem_insert_self _ _)
  have hinj : Function.Injective fun n => g (S n) := by
    intro m n h
    change g (S m) = g (S n) at h
    rcases lt_trichotomy m n with hlt | heq | hlt
    · exact (hg (S n) (by rw [← h]; exact hmem hlt)).elim
    · exact heq
    · exact (hg (S m) (by rw [h]; exact hmem hlt)).elim
  have hrange : ∀ n, ∀ j ∈ S n, j ∈ Set.range fun n => g (S n) := by
    intro n
    induction n with
    | zero => intro j hj; exact (notMem_empty j hj).elim
    | succ n ih =>
      intro j hj
      rw [hS, mem_insert] at hj
      rcases hj with rfl | hj
      · exact ⟨n, rfl⟩
      · exact ih j hj
  refine ⟨fun n => g (S n), hinj, antitone_nat_of_succ_le fun n => hmax _ _ fun h => hg _ (hmono n.le_succ h), fun j hj => ?_⟩
  have hle : ∀ n, u j ≤ u (g (S n)) := fun n => hmax _ _ fun h => hj (hrange n j h)
  have hlim := (hu.comp_injective hinj).tendsto_atTop_zero
  exact le_antisymm (ge_of_tendsto' hlim hle) (h0 j)

theorem antitone_le_div {u : ℕ → ℝ} (h0 : ∀ j, 0 ≤ u j) (hu : Summable u) (ha : Antitone u) {B : ℝ} (hB : ∑' j, u j ≤ B) (j : ℕ) :
    u j ≤ B / (j + 1) := by
  rw [le_div_iff₀ (by positivity)]
  calc u j * (j + 1) = ∑ _i ∈ range (j + 1), u j := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one, mul_comm]
    _ ≤ ∑ i ∈ range (j + 1), u i := sum_le_sum fun i hi => ha (Nat.le_of_lt_succ (mem_range.1 hi))
    _ ≤ ∑' i, u i := hu.sum_le_tsum _ fun i _ => h0 i
    _ ≤ B := hB

end Phi44Eps.Proofs.LeeYang

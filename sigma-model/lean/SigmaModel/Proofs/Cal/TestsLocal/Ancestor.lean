module

public import SigmaModel.Defs.Cal.Averages

/-!
# Ancestors on the reference grids and the splitting of an average
For `CalTestsLocal`, P2:L4819–4825, L5160–5164. Every reference side is the next one times `L`,
so ancestors compose, and the average over the microscopic descendants of a site is a convex
combination of the averages at an intermediate level. No condition on the chain is used.
-/

public section

open MeasureTheory hiding average

namespace SigmaModel.CalTestsLocal

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid}

theorem referenceSide_mul (s : Schedule) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.J) :
    s.sideAt true i = s.sideAt true j * s.L ^ (j - i) := by
  have h : s.J - i = (s.J - j) + (j - i) := by omega
  simp only [Schedule.sideAt, ite_true, referenceSide, h, pow_add, mul_assoc]

/-- The ancestor on a reference grid is the division of both coordinates by a power of `L`. -/
theorem ancestor_reference {i j : Fin (s.J+1)} (hij : i ≤ j) (x : s.LevelSite true i) :
    Cal.ancestor s true i j x =
      (((x.1.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j)),
        ((x.2.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j))) := by
  have hij' : i.val ≤ j.val := hij
  have key : ∀ N : ℕ, i.val + N ≤ s.J → ∀ a : ℕ × ℕ,
      (List.range N).foldl (fun a k =>
        (axisIndex s.L (s.sideAt true (i.val + k) - s.L * s.sideAt true (i.val + k + 1)) a.1,
          axisIndex s.L (s.sideAt true (i.val + k) - s.L * s.sideAt true (i.val + k + 1)) a.2)) a =
        (a.1 / s.L ^ N, a.2 / s.L ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro hN a
      have h : s.sideAt true (i.val + N) - s.L * s.sideAt true (i.val + N + 1) = 0 := by
        rw [referenceSide_mul s (Nat.le_succ (i.val + N)) (by omega),
          show (i.val + N).succ - (i.val + N) = 1 by omega, pow_one, mul_comm]
        exact Nat.sub_self _
      have hA : ∀ y : ℕ, axisIndex s.L 0 y = y / s.L := fun y => by
        unfold axisIndex
        simp
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, h, hA, Nat.div_div_eq_div_mul, pow_succ]
  unfold Cal.ancestor
  dsimp only
  rw [key (j.val - i.val) (by omega)]

/-- Ancestors on the reference grids compose. -/
theorem ancestor_comp (hs : s.Valid) {i w j : Fin (s.J+1)} (hiw : i ≤ w) (hwj : w ≤ j)
    (x : s.LevelSite true i) :
    Cal.ancestor s true w j (Cal.ancestor s true i w x) = Cal.ancestor s true i j x := by
  have h1 : i.val ≤ w.val := hiw
  have h2 : w.val ≤ j.val := hwj
  have hL : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
  have val_div : ∀ y : ZMod (s.sideAt true i),
      ((y.val / s.L ^ (w.val - i.val) : ℕ) : ZMod (s.sideAt true w)).val =
        y.val / s.L ^ (w.val - i.val) := fun y => by
    have _ := s.levelNeZero hs true i
    refine ZMod.val_natCast_of_lt ?_
    rw [Nat.div_lt_iff_lt_mul (pow_pos hL _), ← referenceSide_mul s h1 (by omega)]
    exact ZMod.val_lt y
  have h : j.val - i.val = (w.val - i.val) + (j.val - w.val) := by omega
  rw [ancestor_reference hwj, ancestor_reference hiw, ancestor_reference (hiw.trans hwj)]
  simp only [val_div, Nat.div_div_eq_div_mul, ← pow_add, ← h]

/-- An average over the microscopic descendants splits into averages at an intermediate level,
with nonnegative weights of total mass at most one. -/
theorem average_split (hs : s.Valid) {i j : Fin (s.J+1)} (hij : i ≤ j) (x : s.LevelSite true j) :
    ∃ lam : s.LevelSite true i → ℝ, (∀ w, 0 ≤ lam w) ∧
      ∑ w ∈ descendants s hs true i j {x}, lam w ≤ 1 ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : s.LevelSite true 0 → F),
        Cal.average s hs true 0 j f x =
          ∑ w ∈ descendants s hs true i j {x}, lam w • Cal.average s hs true 0 i f w := by
  have _ := s.levelNeZero hs true 0
  have _ := s.levelNeZero hs true i
  set A := descendants s hs true 0 j {x} with hA
  set B : s.LevelSite true i → Finset (s.LevelSite true 0) :=
    fun w => descendants s hs true 0 i {w} with hB
  have hmaps : ∀ y ∈ A, Cal.ancestor s true 0 i y ∈ descendants s hs true i j {x} := by
    intro y hy
    simp only [hA, descendants, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [ancestor_comp hs (Fin.zero_le i) hij]
  have hfib : ∀ w ∈ descendants s hs true i j {x},
      (A.filter fun y => Cal.ancestor s true 0 i y = w) = B w := by
    intro w hw
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hw
    ext y
    simp only [hA, hB, descendants, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← ancestor_comp hs (Fin.zero_le i) hij, h, hw]
  refine ⟨fun w => ((B w).card : ℝ) / A.card, fun w => by positivity, ?_, ?_⟩
  · have hcard : ∑ w ∈ descendants s hs true i j {x}, (B w).card = A.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      exact Finset.sum_congr rfl fun w hw => by rw [hfib w hw]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcard]
    exact div_self_le_one _
  · intro F _ _ f
    change (A.card : ℝ)⁻¹ • ∑ y ∈ A, f y =
      ∑ w ∈ descendants s hs true i j {x},
        (((B w).card : ℝ) / A.card) • (((B w).card : ℝ)⁻¹ • ∑ y ∈ B w, f y)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hfib w hw, smul_smul]
    rcases (B w).eq_empty_or_nonempty with h | h
    · simp [h]
    · have h0 : ((B w).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ h0, one_div]

end SigmaModel.CalTestsLocal

module

public import SigmaModel.Proofs.Cost.PathLength.Rotations
public import SigmaModel.Proofs.Cost.AngleSpeed.DyadicCount

/-!
# Indices of the selected path, L5041 and L5081

The two matrices at an index are obtained from the prefix ending there.
-/

public section

namespace SigmaModel.CostPathLength

open FormCalc

theorem levels_ne_nil (B : ℕ → ℝ) (k : ℕ) : costLevels B k ≠ [] := by
  rw [costLevels]
  split_ifs <;> exact List.cons_ne_nil _ _

/-- Selected level at a path index. -/
@[expose] noncomputable def level (B : ℕ → ℝ) (k i : ℕ) : ℕ :=
  ((costLevels B k)[i]?).getD 0

theorem level_eq {B : ℕ → ℝ} {k i : ℕ} (hi : i < (costLevels B k).length) :
    level B k i = getElem (costLevels B k) i hi := by
  simp [level, List.getElem?_eq_getElem hi]

theorem level_mem {B : ℕ → ℝ} {k i : ℕ} (hi : i < (costLevels B k).length) :
    level B k i ∈ costLevels B k := by
  rw [level_eq hi]
  exact List.getElem_mem hi

theorem level_zero (B : ℕ → ℝ) (k : ℕ) : level B k 0 = k := by
  unfold level
  rw [costLevels]
  split_ifs with h
  · subst k
    rfl
  · rfl

theorem level_succ {B : ℕ → ℝ} {k i : ℕ} (hi : i + 1 < (costLevels B k).length) :
    level B k (i + 1) = costNextLevel B (level B k i) ∧ 0 < level B k i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [costLevels] at hi
      simp at hi
    · have he : costLevels B k = k :: costLevels B (costNextLevel B k) := by
        rw [costLevels, dite_eq_right hk]
      cases i with
      | zero =>
        rw [level_zero]
        refine ⟨?_, Nat.pos_of_ne_zero hk⟩
        simpa only [level, he, List.getElem?_cons_succ] using level_zero B (costNextLevel B k)
      | succ i =>
        have hi' : i + 1 < (costLevels B (costNextLevel B k)).length := by
          rw [he, List.length_cons] at hi
          omega
        simpa only [level, he, List.getElem?_cons_succ] using
          ih _ (CostAngleSpeed.next_lt hk) hi'

theorem level_last (B : ℕ → ℝ) (k : ℕ) :
    level B k ((costLevels B k).length - 1) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have hz : costLevels B 0 = [0] := by rw [costLevels]; rfl
      rw [hz]
      exact level_zero B 0
    · have he : costLevels B k = k :: costLevels B (costNextLevel B k) := by
        rw [costLevels, dite_eq_right hk]
      have hp : 0 < (costLevels B (costNextLevel B k)).length :=
        List.length_pos_iff.mpr (levels_ne_nil _ _)
      have hn : (costLevels B k).length - 1 =
          ((costLevels B (costNextLevel B k)).length - 1) + 1 := by
        rw [he, List.length_cons]
        omega
      rw [hn]
      simpa only [level, he, List.getElem?_cons_succ] using ih _ (CostAngleSpeed.next_lt hk)

theorem level_antitone {B : ℕ → ℝ} {k i j : ℕ} (hij : i ≤ j)
    (hj : j < (costLevels B k).length) : level B k j ≤ level B k i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hle ih =>
    have hs := level_succ hj
    rw [hs.1]
    exact (CostAngleSpeed.next_lt (Nat.ne_of_gt hs.2)).le.trans (ih (by omega))

/-- The retained prefix matrix at a path index. -/
@[expose] noncomputable def retainedAt {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → ℝ) (k i : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  retain s A ((costLevels B k).take (i + 1))

theorem retainedAt_zero {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → ℝ) (k : ℕ) :
    retainedAt s A B k 0 = horizontalPart (s k) A := by
  unfold retainedAt
  rw [costLevels]
  split_ifs with hk
  · subst k
    simp [retain]
  · simp [retain]

theorem retainedAt_succ {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    {B : ℕ → ℝ} {k i : ℕ} (hi : i + 1 < (costLevels B k).length) :
    retainedAt s A B k (i + 1) =
      horizontalPart (s (level B k (i + 1))) (retainedAt s A B k i) := by
  unfold retainedAt
  rw [level_eq hi, ← List.take_concat_get' _ _ hi, retain_append]
  simp [retain]

theorem retainedAt_horizontal {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) {B : ℕ → ℝ} {k i : ℕ} (hi : i < (costLevels B k).length) :
    horizontalPart (s (level B k i)) (retainedAt s A B k i) = retainedAt s A B k i := by
  cases i with
  | zero =>
    rw [level_zero, retainedAt_zero]
    exact (PinProjections.proof n (s k) A hA).2.2.2.2.2.2.2.1
  | succ i =>
    rw [retainedAt_succ s A hi]
    exact (PinProjections.proof n _ _ (retain_skew s A hA _)).2.2.2.2.2.2.2.1

theorem retainedAt_final {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → ℝ) (k : ℕ) :
    retainedAt s A B k ((costLevels B k).length - 1) = costPathFinal s B k A := by
  unfold retainedAt costPathFinal
  rw [retain_last s A _ (levels_ne_nil B k), List.take_of_length_le]
  have := List.length_pos_iff.mpr (levels_ne_nil B k)
  omega

theorem path_entry_retained {n : ℕ} (s : ℕ → Sph n) (A : Matrix (Fin n) (Fin n) ℝ)
    {B : ℕ → ℝ} {k i : ℕ} (hi : i < (costLevels B k).length) :
    (((costPath s A (costLevels B k))[i]?).getD (0, 0, 0)).1 = level B k i ∧
    (((costPath s A (costLevels B k))[i]?).getD (0, 0, 0)).2.1 =
      retainedAt s A B k i := by
  rw [path_entry s A _ i hi, level_eq hi]
  exact ⟨rfl, rfl⟩

/-- Nonnegative step errors can be summed using all the selected levels. -/
theorem sum_level_errors (B : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) (hf : ∀ l ∈ costLevels B k, 0 ≤ f l) :
    ∑ i ∈ Finset.range ((costLevels B k).length - 1), f (level B k i) ≤
      ((costLevels B k).map f).sum := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le (costLevels B k).length 1))
    (fun i hi _ => hf (level B k i) (level_mem (Finset.mem_range.mp hi)))
  refine h.trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  congr 1
  have he := congrArg (List.map f) (List.ofFn_getElem (xs := costLevels B k))
  rw [List.map_ofFn] at he
  rw [← he]
  congr 1
  funext i
  rw [level_eq i.isLt]
  rfl

end SigmaModel.CostPathLength


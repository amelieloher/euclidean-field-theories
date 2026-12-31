module

public import KPZ.Statements.Sec08.Removal

/-!
# Lemma 8.6: the partition of `[s+1, t-1]` into short intervals

Source: Section 8.5: "Partition `[s+1, t-1]` into `k ≤ t - s` intervals of
length at most one ... Each is the middle half of the interval of twice its length with the same
centre, contained in `[s, t]`."

For `s + 2 < t` and `k ≥ 1` with `t - s - 2 ≤ k`, put `δ = (t - s - 2)/k ≤ 1` and cut `[s+1, t-1]`
at the points `gridPt i = s + 1 + i δ`. The `i`-th cell `[gridPt i, gridPt (i+1)]` is the middle
half of `[gridLeft i, gridRight i]`, which has length `2δ ≤ 2` and lies in `[s, t]`.
`activeSet m` is `[s+1, t-1]` minus the first `m` cells.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Rough

/-- The cut points `s + 1 + i (t - s - 2)/k`. -/
def gridPt (s t : ℝ) (k i : ℕ) : ℝ := s + 1 + i * ((t - s - 2) / k)

/-- The `i`-th cell of the partition. -/
def gridCell (s t : ℝ) (k i : ℕ) : Set ℝ := Set.Icc (gridPt s t k i) (gridPt s t k (i + 1))

/-- The left end of the interval of twice the length of the `i`-th cell, with the same centre. -/
def gridLeft (s t : ℝ) (k i : ℕ) : ℝ := gridPt s t k i - (t - s - 2) / k / 2

/-- The right end of the interval of twice the length of the `i`-th cell, with the same centre. -/
def gridRight (s t : ℝ) (k i : ℕ) : ℝ := gridPt s t k (i + 1) + (t - s - 2) / k / 2

/-- The active set after the removal of the first `m` cells. -/
def activeSet (s t : ℝ) (k m : ℕ) : Set ℝ :=
  Set.Icc (s + 1) (t - 1) \ ⋃ i ∈ Finset.range m, gridCell s t k i

variable {s t : ℝ} {k : ℕ}

theorem gridPt_zero : gridPt s t k 0 = s + 1 := by simp [gridPt]

theorem gridPt_succ (i : ℕ) :
    gridPt s t k (i + 1) = gridPt s t k i + (t - s - 2) / k := by
  unfold gridPt; push_cast; ring

theorem gridPt_k (hk : 0 < k) : gridPt s t k k = t - 1 := by
  have : (k : ℝ) ≠ 0 := by positivity
  simp only [gridPt]
  field_simp
  ring

theorem delta_pos (h : s + 2 < t) (hk : 0 < k) : 0 < (t - s - 2) / k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  apply div_pos <;> linarith

theorem delta_le_one (hk : 0 < k) (hkt : t - s - 2 ≤ k) : (t - s - 2) / k ≤ 1 := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  rwa [div_le_one this]

theorem gridPt_mono (h : s + 2 < t) (hk : 0 < k) {i j : ℕ} (hij : i ≤ j) :
    gridPt s t k i ≤ gridPt s t k j := by
  have := delta_pos h hk
  unfold gridPt
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

theorem middleHalf_grid (i : ℕ) :
    middleHalf (gridLeft s t k i) (gridRight s t k i) = gridCell s t k i := by
  unfold middleHalf gridLeft gridRight gridCell
  congr 1 <;> unfold gridPt <;> push_cast <;> ring

theorem gridLeft_ge (h : s + 2 < t) (hk : 0 < k) (hkt : t - s - 2 ≤ k) (i : ℕ) :
    s ≤ gridLeft s t k i := by
  have h1 := delta_le_one hk hkt
  have h2 := gridPt_mono h hk (Nat.zero_le i)
  rw [gridPt_zero] at h2
  unfold gridLeft
  linarith

theorem gridRight_le (h : s + 2 < t) (hk : 0 < k) (hkt : t - s - 2 ≤ k) {i : ℕ} (hi : i < k) :
    gridRight s t k i ≤ t := by
  have h1 := delta_le_one hk hkt
  have h2 := gridPt_mono h hk (Nat.succ_le_of_lt hi)
  rw [gridPt_k hk] at h2
  unfold gridRight
  linarith

theorem gridLeft_lt (h : s + 2 < t) (hk : 0 < k) (i : ℕ) :
    gridLeft s t k i < gridRight s t k i := by
  have h1 := delta_pos h hk
  have h2 := gridPt_mono h hk (Nat.le_succ i)
  unfold gridLeft gridRight
  linarith

theorem gridRight_sub_gridLeft (hk : 0 < k) (hkt : t - s - 2 ≤ k) (i : ℕ) :
    gridRight s t k i - gridLeft s t k i ≤ 4 := by
  have h1 := delta_le_one hk hkt
  have : gridPt s t k (i + 1) - gridPt s t k i = (t - s - 2) / k := by
    unfold gridPt; push_cast; ring
  unfold gridRight gridLeft
  linarith

theorem cover (h : s + 2 < t) (hk : 0 < k) :
    Set.Icc (s + 1) (t - 1) ⊆ ⋃ i : Fin k, gridCell s t k i := by
  intro r hr
  have hδ := delta_pos h hk
  set δ := (t - s - 2) / (k : ℝ) with hδdef
  have hkδ : (k : ℝ) * δ = t - s - 2 := by
    rw [hδdef]; field_simp
  by_cases hrt : r = t - 1
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine Set.mem_iUnion.2 ⟨⟨m, Nat.lt_succ_self m⟩, ?_, ?_⟩
    · have h3 := gridPt_succ (s := s) (t := t) (k := m + 1) m
      have h4 := gridPt_k (s := s) (t := t) hk
      show gridPt s t (m + 1) m ≤ r
      linarith
    · have h4 := gridPt_k (s := s) (t := t) hk
      show r ≤ gridPt s t (m + 1) (m + 1)
      rw [h4]; exact hrt.le
  · let j := ⌊(r - (s + 1)) / δ⌋₊
    have hr1 : 0 ≤ (r - (s + 1)) / δ := div_nonneg (by linarith [hr.1]) hδ.le
    have hjlt : j < k := by
      have : (r - (s + 1)) / δ < k := by
        rw [div_lt_iff₀ hδ]
        have : r < t - 1 := lt_of_le_of_ne hr.2 hrt
        nlinarith
      exact (Nat.floor_lt hr1).2 (by exact_mod_cast this)
    refine Set.mem_iUnion.2 ⟨⟨j, hjlt⟩, ?_, ?_⟩
    · have := Nat.floor_le hr1
      show s + 1 + (j : ℝ) * δ ≤ r
      have h5 : (j : ℝ) * δ ≤ r - (s + 1) := by
        rwa [le_div_iff₀ hδ] at this
      linarith
    · have := Nat.lt_floor_add_one ((r - (s + 1)) / δ)
      show r ≤ s + 1 + ((j + 1 : ℕ) : ℝ) * δ
      rw [div_lt_iff₀ hδ] at this
      push_cast
      linarith

theorem activeSet_zero : activeSet s t k 0 = Set.Icc (s + 1) (t - 1) := by
  simp [activeSet]

theorem activeSet_succ (m : ℕ) :
    activeSet s t k (m + 1) = activeSet s t k m \ middleHalf (gridLeft s t k m) (gridRight s t k m) := by
  rw [middleHalf_grid]
  unfold activeSet
  rw [Finset.range_add_one]
  ext r
  simp only [Finset.mem_insert, Set.mem_sdiff, Set.mem_iUnion, exists_prop, or_and_right,
    exists_or, exists_eq_left, not_or]
  tauto

theorem activeSet_self (h : s + 2 < t) (hk : 0 < k) : activeSet s t k k = ∅ := by
  unfold activeSet
  rw [Set.sdiff_eq_empty]
  intro r hr
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (cover h hk hr)
  exact Set.mem_iUnion₂.2 ⟨i, Finset.mem_range.2 i.2, hi⟩

theorem measurableSet_gridCell (i : ℕ) : MeasurableSet (gridCell s t k i) := measurableSet_Icc

theorem measurableSet_activeSet (m : ℕ) : MeasurableSet (activeSet s t k m) :=
  measurableSet_Icc.diff (Finset.measurableSet_biUnion _ fun i _ => measurableSet_gridCell i)

theorem isBounded_activeSet (m : ℕ) : Bornology.IsBounded (activeSet s t k m) :=
  (Metric.isBounded_Icc _ _).subset Set.sdiff_subset

theorem activeSet_subset_diff (h : s + 2 < t) (hk : 0 < k) (j : Fin k) :
    Set.Icc (s + 1) (t - 1) \ gridCell s t k j ⊆ ⋃ i : {i : Fin k // i ≠ j}, gridCell s t k i := by
  intro r hr
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (cover h hk hr.1)
  have hij : i ≠ j := by
    rintro rfl
    exact hr.2 hi
  exact Set.mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩

theorem gridCell_inter_subsingleton (h : s + 2 < t) (hk : 0 < k) {i j : ℕ} (hij : i ≠ j) :
    (gridCell s t k i ∩ gridCell s t k j).Subsingleton := by
  wlog hlt : i < j generalizing i j
  · rw [Set.inter_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have h1 := gridPt_mono h hk (Nat.succ_le_of_lt hlt)
  intro a ha b hb
  have e1 : a = gridPt s t k j := le_antisymm (ha.1.2.trans h1) ha.2.1
  have e2 : b = gridPt s t k j := le_antisymm (hb.1.2.trans h1) hb.2.1
  rw [e1, e2]

end KPZ.Rough

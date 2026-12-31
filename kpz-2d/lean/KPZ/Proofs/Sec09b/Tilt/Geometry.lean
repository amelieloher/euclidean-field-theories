module

public import KPZ.Defs.Sec09b.OneInterval
public import KPZ.Statements.Sec08.Removal

/-!
# Removal windows in a partition

Each interior end in Section 9.4 has a four-unit window inside
the full interval. When there is only one interior end, it can be listed twice
for the probability comparison, since a repeated removal leaves the active set unchanged.
-/

open Set

namespace KPZ.TiltProof

public theorem middleHalf_center (r : ℝ) :
    middleHalf (r - 2) (r + 2) = Icc (r - 1) (r + 1) := by
  unfold middleHalf
  congr 1 <;> ring

public theorem endsRemoved_boundary {t : ℝ} :
    endsRemovedSet t 0 t = Icc 1 (t - 1) := by
  ext u
  simp only [endsRemovedSet, mem_sdiff, mem_iUnion, exists_prop, mem_inter_iff,
    mem_insert_iff, mem_singleton_iff, mem_Ioo]
  constructor
  · exact And.left
  · refine fun hu => ⟨hu, ?_⟩
    rintro ⟨r, ⟨rfl | rfl, hr, hrt⟩, _⟩
    · exact lt_irrefl _ hr
    · exact lt_irrefl _ hrt

public theorem partition_removal_windows {s : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n)
    (hn : 2 ≤ n) :
    let t : ℝ := n * s
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    ∃ r : Fin 2 → ℝ,
      (∀ i, 2 ≤ r i ∧ r i ≤ t - 2) ∧
      (∀ i, r i = a ∨ r i = b) ∧
      ({a, b} ∩ Ioo 0 t : Set ℝ) = range r := by
  dsimp only
  let t : ℝ := n * s
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  have hns : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb₀ : 4 ≤ b := by
    have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    dsimp [b]
    nlinarith
  by_cases ha : j = 0
  · have hb : b ≤ t - 2 := by
      dsimp [b, t]
      simp only [ha, Nat.cast_zero, zero_add, one_mul]
      nlinarith
    refine ⟨fun _ => b, fun _ => ⟨by linarith, hb⟩, fun _ => Or.inr rfl, ?_⟩
    ext x
    change x ∈ ({a, b} ∩ Ioo 0 t : Set ℝ) ↔ x ∈ range (fun _ : Fin 2 => b)
    have haz : a = 0 := by simp [a, ha]
    rw [haz]
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ioo, mem_range]
    constructor
    · rintro ⟨rfl | rfl, hx, _⟩
      · exact (lt_irrefl _ hx).elim
      · exact ⟨0, rfl⟩
    · rintro ⟨_, rfl⟩
      exact ⟨Or.inr rfl, by linarith, by linarith⟩
  have haj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  have ha₀ : 4 ≤ a := by
    dsimp [a]
    nlinarith
  have haj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
  have hat : a ≤ t - 2 := by
    dsimp [a, t]
    nlinarith
  by_cases hb : j + 1 = n
  · have hbt : b = t := by simp only [b, t, ← Nat.cast_add_one, hb]
    refine ⟨fun _ => a, fun _ => ⟨by linarith, hat⟩, fun _ => Or.inl rfl, ?_⟩
    change ({a, b} ∩ Ioo 0 t : Set ℝ) = range (fun _ : Fin 2 => a)
    rw [hbt]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ioo, mem_range]
    constructor
    · rintro ⟨rfl | rfl, _, hx⟩
      · exact ⟨0, rfl⟩
      · exact (lt_irrefl _ hx).elim
    · rintro ⟨_, rfl⟩
      exact ⟨Or.inl rfl, by linarith, by linarith⟩
  have hbn : (j : ℝ) + 2 ≤ n := by
    exact_mod_cast (show j + 2 ≤ n by omega)
  have hbt : b ≤ t - 2 := by
    dsimp [b, t]
    nlinarith
  refine ⟨![a, b], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨show 2 ≤ a by linarith, hat⟩
    · exact ⟨show 2 ≤ b by linarith, hbt⟩
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · change ({a, b} ∩ Ioo 0 t : Set ℝ) = range ![a, b]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_Ioo, mem_range]
    constructor
    · rintro ⟨rfl | rfl, _, _⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨Or.inl rfl, by change 0 < a; linarith, by change a < t; linarith⟩
      · exact ⟨Or.inr rfl, by change 0 < b; linarith, by change b < t; linarith⟩

public theorem endsRemoved_eq_windows {t a b : ℝ} (r : Fin 2 → ℝ)
    (hr : ({a, b} ∩ Ioo 0 t : Set ℝ) = range r) :
    endsRemovedSet t a b = Icc 1 (t - 1) \ ⋃ i, middleHalf (r i - 2) (r i + 2) := by
  simp only [endsRemovedSet, hr, middleHalf_center]
  congr 1
  ext u
  simp only [mem_iUnion, exists_prop, mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨r i, ⟨i, rfl⟩, hi⟩

end KPZ.TiltProof

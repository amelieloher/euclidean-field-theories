module

public import SigmaModel.Proofs.Hist.JointLaw.Codes

/-!
# p.cpt.history/joint, attempts of a full run (P2:L1831–1836)

The last attempt at each label is a success and no later move reaches its patch;
a label attempted twice has a failing neighbour.
-/

public section

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
variable {rules : J → MoveRule X Y B block obsBlock n}

lemma mem_foldl_step {S : Finset J} {l : J} (M : List (J × Bool)) :
    ∀ A : Finset J, l ∈ M.foldl (step rules S) A →
      l ∈ A ∨ ∃ a ∈ M, a.2 = true ∧ l ∈ neighbours rules a.1 := by
  induction M with
  | nil => exact fun A h => Or.inl h
  | cons a M ih =>
    intro A h
    rcases ih _ h with h | ⟨b, hb, h2⟩
    · unfold step at h
      split at h
      · rename_i ha
        rcases Finset.mem_union.mp h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨a, List.mem_cons_self, ha, (Finset.mem_inter.mp h).1⟩
      · exact Or.inl (Finset.mem_of_mem_erase h)
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h2⟩

lemma success_of_pending {S : Finset J} {l : J} (M : List (J × Bool)) :
    ∀ A : Finset J, l ∈ A → M.foldl (step rules S) A = ∅ → (l, false) ∈ M := by
  induction M with
  | nil =>
    intro A hl h
    exact absurd (show l ∈ (∅ : Finset J) from h ▸ hl) (Finset.notMem_empty _)
  | cons a M ih =>
    intro A hl h
    by_cases ha : a = (l, false)
    · exact ha ▸ List.mem_cons_self
    refine List.mem_cons_of_mem _ (ih _ ?_ h)
    unfold step
    split
    · exact Finset.mem_union_left _ hl
    · rename_i h2
      exact Finset.mem_erase.mpr
        ⟨fun e => ha (Prod.ext e.symm (by simpa using h2)), hl⟩

lemma good_append {p : J → ℝ} {S : Finset J} (M N : List (J × Bool)) :
    ∀ A : Finset J, Good rules p S A (M ++ N) →
      Good rules p S (M.foldl (step rules S) A) N := by
  induction M with
  | nil => exact fun A h => h
  | cons a M ih => exact fun A h => ih _ h.2

lemma good_final {p : J → ℝ} {S : Finset J} (M : List (J × Bool)) :
    ∀ A : Finset J, Good rules p S A M → M.foldl (step rules S) A = ∅ := by
  induction M with
  | nil => exact fun A h => h
  | cons a M ih => exact fun A h => ih _ h.2

variable {p : J → ℝ} {m : ℕ} {o : Fin m → J × Bool}
  (hg : Good rules p Finset.univ Finset.univ (List.ofFn o))

omit [Fintype J] [LinearOrder J] in
lemma mem_drop_ofFn {α : Type*} (f : Fin m → α) (k : ℕ) (a : α) :
    a ∈ (List.ofFn f).drop k ↔ ∃ i : Fin m, k ≤ i.val ∧ f i = a := by
  rw [List.mem_drop_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨k + i, by omega⟩, Nat.le_add_right _ _, by simpa [Nat.add_comm] using h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i.val - k, by omega, ?_⟩
    have : (⟨k + (i.val - k), by omega⟩ : Fin m) = i := Fin.ext (by
      change k + (i.val - k) = i.val
      omega)
    rw [← h]
    exact congrArg f this

omit [Fintype J] [LinearOrder J] in
lemma ofFn_split (k : Fin m) :
    List.ofFn o = (List.ofFn o).take k.val ++ o k :: (List.ofFn o).drop (k.val + 1) := by
  have hk : k.val < (List.ofFn o).length := by simp
  have h := List.drop_eq_getElem_cons hk
  rw [List.getElem_ofFn] at h
  rw [Fin.eta] at h
  rw [← h, List.take_append_drop]

include hg in
/-- Every label is attempted. -/
lemma exists_attempt (l : J) : ∃ k, (o k).1 = l := by
  have h := success_of_pending (rules := rules) (List.ofFn o) Finset.univ
    (Finset.mem_univ l) (good_final _ _ hg)
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp h
  exact ⟨k, congrArg Prod.fst hk⟩

include hg in
/-- After a failure next to `l`, the label `l` succeeds later. -/
lemma later_success (M N : List (J × Bool)) (c : J × Bool) (l : J)
    (h : List.ofFn o = M ++ c :: N) (hc : c.2 = true) (hl : l ∈ neighbours rules c.1) :
    (l, false) ∈ N := by
  have h1 := good_append M (c :: N) _ (h ▸ hg)
  refine success_of_pending (rules := rules) (S := Finset.univ) N _ ?_ (good_final _ _ h1.2)
  unfold step
  rw [ite_eq_left hc]
  exact Finset.mem_union_right _ (by simpa using hl)

include hg in
/-- The last attempt at a label is a success. -/
lemma last_success (k : Fin m) (hlast : ∀ k', k < k' → (o k').1 ≠ (o k).1) :
    (o k).2 = false := by
  cases hc : (o k).2
  · rfl
  have h := later_success hg _ _ _ (o k).1 (ofFn_split k) hc (self_mem_neighbours rules _)
  obtain ⟨i, hi, e⟩ := (mem_drop_ofFn o _ _).mp h
  exact absurd (congrArg Prod.fst e) (hlast i (Fin.lt_def.mpr (by omega)))

include hg in
/-- No later failure is next to the label of a last attempt. -/
lemma last_far (k : Fin m) (hlast : ∀ k', k < k' → (o k').1 ≠ (o k).1)
    (k' : Fin m) (hk : k < k') (hf : (o k').2 = true) :
    (o k).1 ∉ neighbours rules (o k').1 := by
  intro hn
  have h := later_success hg _ _ _ (o k).1 (ofFn_split k') hf hn
  obtain ⟨i, hi, e⟩ := (mem_drop_ofFn o _ _).mp h
  have hk' := Fin.lt_def.mp hk
  exact hlast i (Fin.lt_def.mpr (by omega)) (by rw [e])

include hg in
/-- A label attempted again has a failing neighbour. -/
lemma again_near (k k' : Fin m) (hk : k < k') (he : (o k').1 = (o k).1) :
    ∃ i, (o i).2 = true ∧ (o k).1 ∈ neighbours rules (o i).1 := by
  cases hc : (o k).2
  swap
  · exact ⟨k, hc, self_mem_neighbours rules _⟩
  have hk' := Fin.lt_def.mp hk
  have hmem : o k' ∈ (List.ofFn o).drop (k.val + 1) :=
    (mem_drop_ofFn o _ _).mpr ⟨k', hk', rfl⟩
  obtain ⟨M, N, hMN⟩ := List.append_of_mem hmem
  have h1 := good_append ((List.ofFn o).take k.val) (o k :: (List.ofFn o).drop (k.val + 1)) _
    (ofFn_split (o := o) k ▸ hg)
  have h2 := h1.2
  rw [hMN] at h2
  have h3 := (good_append M (o k' :: N) _ h2).1.1
  rcases mem_foldl_step M _ h3 with h | ⟨a, ha, haf, han⟩
  · unfold step at h
    rw [ite_eq_right (by simp [hc]), he] at h
    exact absurd rfl (Finset.mem_erase.mp h).1
  · have : a ∈ (List.ofFn o).drop (k.val + 1) := hMN ▸ List.mem_append_left _ ha
    obtain ⟨i, -, rfl⟩ := (mem_drop_ofFn o _ _).mp this
    exact ⟨i, haf, he ▸ han⟩

end SigmaModel.HistoryJointLaw

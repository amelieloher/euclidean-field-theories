module

public import SigmaModel.Statements.Euclid.TreeRecursion

/-!
# Finite expansion of the response recursion
P2:L2627–2633. Occurrences are retained in the choice of each partition.
-/

@[expose] public section

namespace SigmaModel.EuclidTreeExpansion

open Finset

noncomputable section

variable {α ι : Type} [DecidableEq α] [Fintype ι]

/-- Split off direct occurrences and partition the remaining occurrences.
The excluded term has a single child with the same occurrence set. -/
abbrev Split (J : Finset α) :=
  Σ D : J.powerset, {π : Finpartition (J \ D.val) // ¬ (D.val = ∅ ∧ π.parts = {J})}

abbrev Split.parts {J : Finset α} (s : Split J) : Finset (Finset α) := s.2.val.parts

theorem Split.direct_subset {J : Finset α} (s : Split J) : s.1.val ⊆ J :=
  mem_powerset.mp s.1.property

theorem Split.part_nonempty {J : Finset α} (s : Split J) (B : s.parts) :
    B.val.Nonempty := by
  exact nonempty_iff_ne_empty.mpr (s.2.val.ne_bot B.property)

theorem Split.part_subset {J : Finset α} (s : Split J) (B : s.parts) :
    B.val ⊆ J := (s.2.val.le B.property).trans sdiff_subset

theorem Split.part_ssubset {J : Finset α} (s : Split J) (B : s.parts) :
    B.val ⊂ J := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨s.part_subset B, ?_⟩
  intro h
  have hD : s.1.val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have := s.2.val.le B.property (h.symm ▸ s.direct_subset ha)
    exact (mem_sdiff.mp this).2 ha
  apply s.2.property
  refine ⟨hD, ?_⟩
  apply eq_singleton_iff_unique_mem.mpr
  have hJ : J ∈ s.parts := by simpa only [← h] using B.property
  refine ⟨hJ, ?_⟩
  intro C hC
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr (s.2.val.ne_bot hC)
  exact (s.2.val.part_eq_of_mem hC ha).symm.trans
    (s.2.val.part_eq_of_mem hJ (mem_sdiff.mp (s.2.val.le hC ha)).1)

/-- A fully expanded decorated response, with an upper bound on depth. -/
@[reducible] def Choice (ι : Type) : ℕ → Finset α → Type
  | 0, _ => Empty
  | r+1, J => Σ s : Split J, ι × (s.parts → ι) × (∀ B : s.parts, Choice ι r B.val)

/-- Finiteness follows by induction on depth, using finite partition choices. -/
instance choiceFintype (r : ℕ) (J : Finset α) : Fintype (Choice ι r J) := by
  classical
  induction r generalizing J with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ r ih =>
    letI (B : Finset α) : Fintype (Choice ι r B) := ih B
    exact inferInstanceAs (Fintype
      (Σ s : Split J, ι × (s.parts → ι) × (∀ B : s.parts, Choice ι r B.val)))

variable {κ : Type}

/-- Weight of a fully expanded response including both component factors on
the incoming edge. -/
def weight (label : α → κ) (d : ℕ) (K : ι → ι → ℝ)
    (A : List κ → List ι → ℝ) :
    (r : ℕ) → (J : Finset α) → ι → Choice ι r J → ℝ
  | 0, _, _, c => nomatch c
  | r+1, _J, x, c =>
    let s := c.1
    let y := c.2.1
    let site := c.2.2.1
    (d : ℝ)^2 * K x y * A (s.1.val.toList.map label) (y :: s.parts.attach.toList.map site) *
      ∏ B : s.parts, weight label d K A r B.val (site B) (c.2.2.2 B)

private theorem sum_split {J : Finset α}
    (f : (D : J.powerset) → Finpartition (J \ D.val) → ℝ) :
    (∑ s : Split J, f s.1 s.2.val) =
      ∑ D : J.powerset, ∑ π : Finpartition (J \ D.val),
        if D.val = ∅ ∧ π.parts = {J} then 0 else f D π := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro D _
  change (∑ π : {π : Finpartition (J \ D.val) // ¬ (D.val = ∅ ∧ π.parts = {J})},
    f D π.val) = _
  rw [← Finset.sum_subtype (univ.filter
    (fun π : Finpartition (J \ D.val) => ¬ (D.val = ∅ ∧ π.parts = {J})))
    (by simp) (f D), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro π _
  by_cases h : D.val = ∅ ∧ π.parts = {J} <;> simp [h]

theorem sum_weight {m : ℕ} (label : Fin m → κ) [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (d : ℕ) (K : ι → ι → ℝ) (A : List κ → List ι → ℝ)
    (r : ℕ) (J : Finset (Fin m)) (x : ι) :
    (∑ c : Choice ι r J, weight label d K A r J x c) =
      (d : ℝ) * euclidResponseMajorant d label K A r J x := by
  classical
  induction r generalizing J x with
  | zero =>
    change (∑ c : Empty, _) = _
    simp [euclidResponseMajorant, Finset.sum_empty]
  | succ r ih =>
    rw [euclidResponseMajorant]
    change (∑ c : (Σ s : Split J,
      ι × (s.parts → ι) × (∀ B : s.parts, Choice ι r B.val)), _) = _
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type, weight]
    simp_rw [← Finset.mul_sum, ← Fintype.prod_sum, ih]
    conv_rhs =>
      rw [Finset.mul_sum, ← Finset.sum_attach (J.powerset), ← Finset.univ_eq_attach]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [sum_split (fun D π => ∑ y : ι, ∑ site : π.parts → ι,
      (d : ℝ)^2 * K x y * A (D.val.toList.map label) (y :: π.parts.attach.toList.map site) *
        ∏ B : π.parts, (d : ℝ) * euclidResponseMajorant d label K A r B.val (site B))]
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro π _
    split
    · rfl
    · simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro site _
      ring

end

end SigmaModel.EuclidTreeExpansion

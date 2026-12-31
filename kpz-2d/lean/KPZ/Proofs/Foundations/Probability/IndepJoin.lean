module

public import KPZ.Statements.Foundations.GeneralProbability

/-!
# Independence of a fresh variable from a join

`IndepJoin.Stmt`: if `m₁ ⊥ m₂` and `m₃ ⊥ m₁ ⊔ m₂` then `m₁, m₂, m₃` are mutually independent.
Proof: for events `A ∈ m₁`, `B ∈ m₂`, `C ∈ m₃` (the missing ones replaced by `univ`),
`P(A ∩ B ∩ C) = P(C) P(A ∩ B) = P(A) P(B) P(C)`, with `A ∩ B ∈ m₁ ⊔ m₂`.
-/

open MeasureTheory ProbabilityTheory

namespace KPZ.Foundations

public theorem indepJoin : IndepJoin.Stmt := by
  intro Ω mΩ P _ m₁ m₂ m₃ h₁ h₂ h₃ h12 h3
  rw [iIndep_iff]
  intro s f hf
  classical
  let A : Fin 3 → Set Ω := fun i => if i ∈ s then f i else Set.univ
  have hA : ∀ i, MeasurableSet[![m₁, m₂, m₃] i] (A i) := by
    intro i
    by_cases hi : i ∈ s
    · simpa [A, hi] using hf i hi
    · simp [A, hi]
  have hinter : ⋂ i ∈ s, f i = ⋂ i, A i := by
    ext x
    simp only [Set.mem_iInter, A]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simp [hi, h]
    · intro h i hi
      simpa [hi] using h i
  have hprod : ∏ i ∈ s, P (f i) = ∏ i, P (A i) := by
    rw [← Finset.prod_subset (Finset.subset_univ s)]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [A, hi]
    · intro i _ hi
      simp [A, hi]
  rw [hinter, hprod]
  have a0 : MeasurableSet[m₁] (A 0) := hA 0
  have a1 : MeasurableSet[m₂] (A 1) := hA 1
  have a2 : MeasurableSet[m₃] (A 2) := hA 2
  have a01 : MeasurableSet[m₁ ⊔ m₂] (A 0 ∩ A 1) :=
    (le_sup_left (a := m₁) (b := m₂) _ a0).inter
      (le_sup_right (a := m₁) (b := m₂) _ a1)
  have e : ⋂ i, A i = A 2 ∩ (A 0 ∩ A 1) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h 2, h 0, h 1⟩
    · rintro ⟨h2, h0, h1⟩ i
      fin_cases i
      exacts [h0, h1, h2]
  rw [e, (Indep_iff _ _ _).1 h3 _ _ a2 a01, (Indep_iff _ _ _).1 h12 _ _ a0 a1, Fin.prod_univ_three]
  ring

end KPZ.Foundations

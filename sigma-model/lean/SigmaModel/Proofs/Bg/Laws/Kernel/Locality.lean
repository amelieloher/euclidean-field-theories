module

public import SigmaModel.Statements.Bg.Laws.CondTower

/-!
# Locality of the conditional law

`CondLawLocality` follows from the bonds in L203–L209 and is used in L4778 and L7508.
The locality argument adapts an argument of the author.
-/

public section

namespace SigmaModel.Bg

/-- Each endpoint of a bond meeting the region lies inside or among its exterior neighbours. -/
theorem LawKernel.bond_endpoints {t w : ℕ} {Q : Finset (Site t w)} {i : Fin 2}
    {x : Site t w} (hx : x ∈ bondsMeeting Q i) :
    (x ∈ Q ∨ x ∈ exteriorNeighbours Q) ∧
      (x + step t w i ∈ Q ∨ x + step t w i ∈ exteriorNeighbours Q) := by
  have hEnds : x ∈ Q ∨ x + step t w i ∈ Q := by
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl h
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
      exact Or.inr ((sub_eq_iff_eq_add.mp he) ▸ hy)
  constructor
  · by_cases h : x ∈ Q
    · exact Or.inl h
    · exact Or.inr ⟨h, _, hEnds.resolve_left h, i, Or.inr rfl⟩
  · by_cases h : x + step t w i ∈ Q
    · exact Or.inl h
    · exact Or.inr ⟨h, _, hEnds.resolve_right h, i, Or.inl rfl⟩

private theorem conditional_energy_congr {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w))
    {η η' : Config (Site t w) n} (hη : Set.EqOn η η' (exteriorNeighbours Q))
    (q : Config Q n) : energyOn β Q (glue Q q η) = energyOn β Q (glue Q q η') := by
  have agree (x : Site t w) (hx : x ∈ Q ∨ x ∈ exteriorNeighbours Q) :
      glue Q q η x = glue Q q η' x := by
    by_cases h : x ∈ Q
    · simp [glue, h]
    · simpa [glue, h] using hη (hx.resolve_left h)
  unfold energyOn
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨h₁, h₂⟩ := LawKernel.bond_endpoints hx
  simp only [bondEnergy, agree x h₁, agree _ h₂]

theorem CondLawLocality.proof : CondLawLocality.Stmt := by
  intro n t w β Q η η' hη
  simp only [condLaw, conditional_energy_congr β Q hη]

end SigmaModel.Bg

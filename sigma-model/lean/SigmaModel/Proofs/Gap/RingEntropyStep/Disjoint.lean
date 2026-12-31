module

public import SigmaModel.Proofs.Gap.RingEntropyStep.Pieces

/-!
# The free blocks are disjoint (towards `GapRingEntropyStep`)

P2:L5848–5851. Distinct free blocks of the two rings are disjoint, and no read strip meets a
free block.
-/

public section

namespace SigmaModel.GapRingEntropyStep.Shape

variable {g : Shape}

/-- A side piece, including its read strips, lies off the free blocks of the other pieces. -/
private theorem not_mem_side_side (hg : g.Good) {ρ axis high ρ' axis' high' : Bool}
    {i : Fin (g.count ρ axis)} {j : Fin (g.count ρ' axis')}
    (hne : (⟨(ρ, axis, high), i⟩ : Σ σ : Bool × Bool × Bool, Fin (g.count σ.1 σ.2.1)) ≠
      ⟨(ρ', axis', high'), j⟩)
    (x : ℤ × ℤ) (hx : x ∈ g.winZ (.inl ⟨(ρ, axis, high), i⟩))
    (hy : x ∈ g.blockZ (.inl ⟨(ρ', axis', high'), j⟩))
    (hn : x ∈ g.blockZ (.inl ⟨(ρ, axis, high), i⟩) ∨
      x ∈ g.readZ (.inl ⟨(ρ, axis, high), i⟩)) : False := by
  have hk := hg.k_pos
  have hkr := hg.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  have h := side_bounds hg ρ axis i
  have h' := side_bounds hg ρ' axis' j
  by_cases hσ : ρ = ρ' ∧ axis = axis' ∧ high = high'
  · obtain ⟨rfl, rfl, rfl⟩ := hσ
    have hij : i.1 ≠ j.1 := fun hh => hne (by rw [Fin.ext hh])
    have ht : (bif axis then x.1 else x.2) < g.a1 ρ axis i ∧
        g.a0 ρ i ≤ (bif axis then x.1 else x.2) := by
      rcases hn with hn | hn
      · simp only [blockZ, mem_sbox] at hn
        exact ⟨hn.1.2, hn.1.1⟩
      · simp only [readZ, Finset.mem_union, mem_sbox] at hn
        rcases hn with hn | hn <;> exact ⟨hn.1.2, hn.1.1⟩
    simp only [blockZ, mem_sbox] at hy
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := a1_le_a0 (g := g) (ρ := ρ) (axis := axis) hlt
      omega
    · have := a1_le_a0 (g := g) (ρ := ρ) (axis := axis) hlt
      omega
  · clear hne
    simp only [blockZ, readZ, Finset.mem_union, mem_sbox] at hy hn
    cases ρ <;> cases ρ' <;> cases axis <;> cases axis' <;> cases high <;> cases high' <;>
      simp only [Bool.true_eq_false, Bool.false_eq_true, and_true, and_false,
        not_false_eq_true, not_true_eq_false] at hσ <;>
      simp only [n0, tlo, thi, rad, Bool.cond_true, Bool.cond_false] at h h' hy hn <;>
      omega

private theorem not_mem_side_corner (hg : g.Good) {ρ axis high ρ' hx' hy' : Bool}
    {i : Fin (g.count ρ axis)} (x : ℤ × ℤ)
    (hn : x ∈ g.blockZ (.inl ⟨(ρ, axis, high), i⟩) ∨
      x ∈ g.readZ (.inl ⟨(ρ, axis, high), i⟩))
    (hy : x ∈ g.blockZ (.inr (ρ', hx', hy'))) : False := by
  have hk := hg.k_pos
  have hkr := hg.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  have h := side_bounds hg ρ axis i
  simp only [blockZ, readZ, Finset.mem_union, mem_sbox, mem_box] at hy hn
  cases ρ <;> cases ρ' <;> cases axis <;> cases high <;> cases hx' <;> cases hy' <;>
    simp only [n0, tlo, thi, rad, corner, Bool.cond_true, Bool.cond_false] at h hy hn <;>
    omega

theorem blockZ_disjoint (hg : g.Good) {p p' : g.Index} (hne : p ≠ p') :
    Disjoint (g.blockZ p) (g.blockZ p') := by
  have hk := hg.k_pos
  have hkr := hg.k_le
  have hW := hg.W_pos
  have hH := hg.H_pos
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases p with ⟨⟨ρ, axis, high⟩, i⟩ | ⟨ρ, hx1, hy1⟩ <;>
    rcases p' with ⟨⟨ρ', axis', high'⟩, j⟩ | ⟨ρ', hx2, hy2⟩
  · exact not_mem_side_side hg (fun h => hne (congrArg _ h)) x
      (blockZ_subset_winZ hg _ hx) hy (Or.inl hx)
  · exact not_mem_side_corner hg x (Or.inl hx) hy
  · exact not_mem_side_corner hg x (Or.inl hy) hx
  · simp only [blockZ, mem_box] at hx hy
    have hne' : ¬(ρ = ρ' ∧ hx1 = hx2 ∧ hy1 = hy2) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hne rfl
    cases ρ <;> cases ρ' <;> cases hx1 <;> cases hx2 <;> cases hy1 <;> cases hy2 <;>
      simp only [Bool.true_eq_false, Bool.false_eq_true, and_true, and_false,
        not_false_eq_true, not_true_eq_false] at hne' <;>
      simp only [corner, rad, Bool.cond_true, Bool.cond_false] at hx hy <;>
      omega

theorem readZ_disjoint_blockZ (hg : g.Good) (p p' : g.Index) :
    Disjoint (g.readZ p) (g.blockZ p') := by
  have hk := hg.k_pos
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases p with ⟨⟨ρ, axis, high⟩, i⟩ | σ
  swap
  · simp [readZ] at hx
  rcases p' with ⟨⟨ρ', axis', high'⟩, j⟩ | ⟨ρ', hx2, hy2⟩
  swap
  · exact not_mem_side_corner hg x (Or.inr hx) hy
  by_cases hσ : (⟨(ρ, axis, high), i⟩ : Σ σ : Bool × Bool × Bool, Fin (g.count σ.1 σ.2.1)) =
      ⟨(ρ', axis', high'), j⟩
  · -- the block of the same piece lies between the two strips
    rw [← hσ] at hy
    simp only [readZ, blockZ, Finset.mem_union, mem_sbox] at hx hy
    omega
  · exact not_mem_side_side hg hσ x (readZ_subset_winZ hg _ hx) hy (Or.inr hx)

end SigmaModel.GapRingEntropyStep.Shape

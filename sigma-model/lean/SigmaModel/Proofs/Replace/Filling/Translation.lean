module

public import SigmaModel.Proofs.Replace.Filling.CellGeometry

/-! Translation of a plane square and its bond sums, P2:L1381–1398. -/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel.ReplaceFilling

def translateBond (a : Site 0 0) : Bond 0 ≃ Bond 0 where
  toFun e := (a+e.1,e.2)
  invFun e := (e.1-a,e.2)
  left_inv e := by rcases e with ⟨x,d⟩; simp
  right_inv e := by rcases e with ⟨x,d⟩; simp

theorem translateBond_tip (a : Site 0 0) (e : Bond 0) :
    (translateBond a e).tip = a+e.tip := by
  simp [translateBond, Bond.tip, add_assoc]

theorem translate_sites (a x : Site 0 0) (n : ℕ) :
    (a+x) ∈ (MeshCell.mk a n).sites ↔ x ∈ (MeshCell.mk 0 n).sites := by
  rw [mem_cell_sites,mem_cell_sites]
  have hx : planeX (a+x) = planeX a + planeX x := rfl
  have hy : planeY (a+x) = planeY a + planeY x := rfl
  simp only [hx,hy,add_sub_cancel_left]
  change (_ ∧ _ ∧ _ ∧ _) ↔
    (0 ≤ planeX x-0 ∧ planeX x-0 ≤ (n:ℤ) ∧ 0 ≤ planeY x-0 ∧ planeY x-0 ≤ (n:ℤ))
  simp

theorem translate_boundary (a x : Site 0 0) (n : ℕ) :
    (a+x) ∈ (MeshCell.mk a n).boundary ↔ x ∈ (MeshCell.mk 0 n).boundary := by
  rw [mem_cell_boundary,mem_cell_boundary,translate_sites]
  have hx : planeX (a+x) = planeX a + planeX x := rfl
  have hy : planeY (a+x) = planeY a + planeY x := rfl
  simp only [hx,hy,add_sub_cancel_left]
  have h₁ : planeX (0 : Site 0 0) = 0 := rfl
  have h₂ : planeY (0 : Site 0 0) = 0 := rfl
  rw [h₁,h₂,sub_zero,sub_zero]

theorem translate_bonds (a : Site 0 0) (n : ℕ) (e : Bond 0) :
    translateBond a e ∈ (MeshCell.mk a n).bonds ↔ e ∈ (MeshCell.mk 0 n).bonds := by
  rw [MeshCell.bonds,MeshCell.bonds,mem_inside_bonds,mem_inside_bonds,translateBond_tip]
  change (a+e.1 ∈ (MeshCell.mk a n).sites ∧ _) ↔ _
  rw [translate_sites,translate_sites]

theorem translate_boundary_bonds (a : Site 0 0) (n : ℕ) (e : Bond 0) :
    translateBond a e ∈ insideBonds (MeshCell.mk a n).boundary ↔
      e ∈ insideBonds (MeshCell.mk 0 n).boundary := by
  rw [mem_inside_bonds,mem_inside_bonds,translateBond_tip]
  change (a+e.1 ∈ (MeshCell.mk a n).boundary ∧ _) ↔ _
  rw [translate_boundary,translate_boundary]

theorem translate_chord (a : Site 0 0) (q : Config (Site 0 0) 3) (e : Bond 0) :
    chord q (translateBond a e) = chord (fun x => q (a+x)) e := by
  rw [chord,chord,translateBond_tip]
  rfl

theorem translate_sum {a : Site 0 0} {B B' : Finset (Bond 0)}
    (hB : ∀ e, translateBond a e ∈ B' ↔ e ∈ B)
    (q : Config (Site 0 0) 3) (j : ℝ) :
    ∑ e ∈ B', chord q e^j = ∑ e ∈ B, chord (fun x => q (a+x)) e^j := by
  symm
  refine Finset.sum_equiv (translateBond a) (fun e => (hB e).symm) ?_
  intro e he
  rw [translate_chord]

end SigmaModel.ReplaceFilling

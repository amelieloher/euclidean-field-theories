module

public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import SigmaModel.Statements.Bg.Lattice.CellPoincare

/-! Cell partition and indexing for the refinement identity, L7917–L7921. -/

public section

open MeasureTheory Set Function

namespace SigmaModel.Bg.Cell

/-- The mass of a parent cell is the sum of the masses of its children. -/
theorem sum_childMass {f : Amb 2 → ℝ} (hf : Integrable f) (a : Amb 2)
    {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L) (z : Lattice) :
    (∑ k : Fin 2 → Fin L, cellMass f a (h / L) (childIndex z k)) = cellMass f a h z := by
  have hd : 0 < h / (L : ℝ) := by positivity
  have hdis : Pairwise (Disjoint on fun k : Fin 2 → Fin L =>
      gridCell a (h / L) (childIndex z k)) := by
    intro j k hjk
    apply disjoint_gridCell a hd
    intro he
    exact hjk (congrArg Prod.snd (childIndex_injective hL (a₁ := (z, j)) (a₂ := (z, k)) he))
  unfold cellMass
  rw [← integral_iUnion_fintype (fun _ => measurableSet_gridCell _ _ _) hdis
    (fun _ => hf.integrableOn), iUnion_childCells a hh hL]

/-- Every child label has a unique parent label and offset, including negative indices. -/
@[expose] noncomputable def childEquiv {L : ℕ} (hL : 0 < L) :
    Lattice × (Fin 2 → Fin L) ≃ Lattice :=
  Equiv.ofBijective (fun p => childIndex p.1 p.2) ⟨childIndex_injective hL, by
    intro y
    have hL' : (0 : ℤ) < L := by exact_mod_cast hL
    let z : Lattice := fun i => y i / (L : ℤ)
    let k : Fin 2 → Fin L := fun i =>
      ⟨(y i % (L : ℤ)).toNat, by
        have h₁ := Int.emod_nonneg (y i) hL'.ne'
        have h₂ := Int.emod_lt_of_pos (y i) hL'
        omega⟩
    refine ⟨(z,k), ?_⟩
    funext i
    have hm := Int.emod_nonneg (y i) hL'.ne'
    simp only [childIndex, z, k, Int.ofNat_toNat, max_eq_left hm]
    exact Int.mul_ediv_add_emod (y i) (L : ℤ)⟩

end SigmaModel.Bg.Cell

module

public import SigmaModel.Proofs.Exp.SquareSymmetry.GeometryFactors
public import SigmaModel.Proofs.Exp.SquareSymmetry.Paths

/-! Retained paths and old terms for WeightSquareSymmetry (L1463–L1468, L1752). -/

public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h
local notation "b" => fineBond D.g h
local notation "v'" => coarseSite h
local notation "b'" => coarseBond h

theorem blocksOf_sym (P : Finset Lattice) :
    blocksOf D.g Periods.plane Periods.plane (P.map (v).toEmbedding) =
      regionMap h (blocksOf D.g Periods.plane Periods.plane P) := by
  classical
  unfold blocksOf regionMap
  ext Y
  simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨D.g.index y,⟨y,hy,rfl⟩,?_⟩
    exact (index_sym J.lawful h J.compatible y).symm
  · rintro ⟨Y,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨D.g.symSite h x,⟨x,hx,rfl⟩,?_⟩
    exact index_sym J.lawful h J.compatible x


end SigmaModel.ExpSquareSymmetry

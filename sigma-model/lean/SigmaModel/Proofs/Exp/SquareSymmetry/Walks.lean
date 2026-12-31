module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateEnergy
public import SigmaModel.Proofs.Exp.SquareSymmetry.WalkBase

/-! Walk sums for WeightSquareSymmetry (L1460–L1461, L1604–L1634, L1752).
The matrix reindexing is adapted from the sigma-model repository's Exp/Translation/Walks.lean.
-/

@[expose] public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep pullMatrix pullMatrix_apply pullMatrix_inv traceTerm_reindex
  chordMat_reindex tangentTerm_reindex walkDiag_reindex windowDefect_reindex)

noncomputable local instance (P : Finset Lattice) : DecidableEq P :=
  @Subtype.instDecidableEq Lattice (fun x => x ∈ P) (Classical.decEq Lattice)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}

local notation "X" => PlaneStep D F K
variable (J : SquareData D h) (s : StepState n Lattice Lattice)
include J
local notation "s'" => pushState D.g h s
local notation "v₀" => fineSite D.g h

private theorem muWalk_sym (R : Finset Lattice) :
    (fun y : (X).freeIn s' (regionMap h R) => (X).mu s' y) ∘
      walkEquiv J s R = (fun y : (X).freeIn s R => (X).mu s y) :=
  funext fun y => mu_sym (F := F) (K := K) J s y.val

theorem matAt_sym (R : Finset Lattice) (j : ℕ) (x : (X).freeIn s R) :
    (X).matAt s' (regionMap h R) j (walkEquiv J s R x) = (X).matAt s R j x := by
  unfold StepOn.matAt
  dsimp only
  have hA := walkA_sym (F := F) (K := K) J s R
  rw [traceWalk_sym J s R x _ _ hA,
    tangentWalk_sym J s R x _ _ hA, tangentWalk_sym J s R x _ _ hA,
    coordWalk_sym J s R, muWalk_sym J s R]

theorem resAt_sym (R : Finset Lattice) (x : (X).freeIn s R) :
    (X).resAt s' (regionMap h R) (walkEquiv J s R x) = (X).resAt s R x := by
  classical
  unfold StepOn.resAt
  dsimp only
  have hA := walkA_sym (F := F) (K := K) J s R
  have hH := walkH_sym (F := F) (K := K) J s R
  have ht := resTangent_sym (F := F) (K := K) J s R x (fun y => (X).coord (s').V (s').q y)
  have hm := resTangent_sym (F := F) (K := K) J s R x (fun y => (X).mu s' y)
  rw [ht, hm]
  simp only [traceWalk_sym J s R x _ _ hA, traceWalk_sym J s R x _ _ hH,
    tangentWalk_sym J s R x _ _ hA, tangentWalk_sym J s R x _ _ hH,
    coordWalk_sym J s R, muWalk_sym J s R,
    walkEquiv_val, defectWalk_sym J s, resolventWalk_sym J s]

theorem matExp_sym (j : Fin 3) (o : Lattice) (P : Finset Lattice) :
    (X).matExp s' j (symMap h o) (regionMap h P) = (X).matExp s j o P := by
  unfold StepOn.matExp
  apply walkSum_sym (F := F) (K := K) J s
  intro R x
  simp only [matAt_sym (F := F) (K := K) J s]

theorem resExp_sym (o : Lattice) (P : Finset Lattice) :
    (X).resExp s' (symMap h o) (regionMap h P) = (X).resExp s o P := by
  unfold StepOn.resExp
  exact walkSum_sym (F := F) (K := K) J s o P _ _ (resAt_sym (F := F) (K := K) J s)

end SigmaModel.ExpSquareSymmetry







module

public import SigmaModel.Proofs.Exp.SquareSymmetry.StateKernels

/-! Squares, affine fields and means under the square action (L1217–L1224, L1324–L1329, L1752). -/

@[expose] public section

open scoped Matrix
open Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (H : SquareData D h) (s : StepState n Lattice Lattice)
include H

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => H.geometry (F := F) (K := K)

noncomputable def fineSigned : SignedEquiv ((X).edges s.B) ((X).edges (s').B) :=
  ⟨(G).fineEdgeEquiv s.B, fun e => sign h e, fun e => sign_sq h e⟩

noncomputable def coarseSigned :
    SignedEquiv (Periods.plane.bondsIn s.B) (Periods.plane.bondsIn (s').B) :=
  ⟨(G).coarseEdgeEquiv s.B, fun e => sign h e, fun e => sign_sq h e⟩

noncomputable def faceSigned :
    SignedEquiv (Periods.plane.plaquettesIn s.B) (Periods.plane.plaquettesIn (s').B) :=
  ⟨(G).faceEquiv s.B, fun _ => faceSign h, fun _ => faceSign_sq h⟩

noncomputable def normalSigned :
    SignedEquiv ((Fin 2 × Periods.plane.bondsIn s.B) ⊕ Periods.plane.plaquettesIn s.B)
      ((Fin 2 × Periods.plane.bondsIn (s').B) ⊕ Periods.plane.plaquettesIn (s').B) :=
  (coarseSigned (F := F) (K := K) H s).tag.sum (faceSigned (F := F) (K := K) H s)

theorem fineSigned_val (e : (X).edges s.B) :
    ((fineSigned H s).equiv e).val = D.g.symBond h e := rfl

theorem coarseSigned_val (e : Periods.plane.bondsIn s.B) :
    ((coarseSigned (F := F) (K := K) H s).equiv e).val = symEdge h e := rfl

theorem fineSigned_sign (e : (X).edges s.B) :
    (fineSigned H s).sign e = sign h e := rfl

theorem coarseSigned_sign (e : Periods.plane.bondsIn s.B) :
    (coarseSigned (F := F) (K := K) H s).sign e = sign h e := rfl

end SigmaModel.ExpSquareSymmetry

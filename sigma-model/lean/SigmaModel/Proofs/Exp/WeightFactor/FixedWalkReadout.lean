module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkChart
public import SigmaModel.Proofs.Exp.WeightFactor.MatrixPartialPairs

/-! # Matrix insertions with the finite indexing set fixed by the geometry (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Read the ordinary insertion at a site of a fixed finite index set. -/
theorem fixed_matAt (X : StepOn ℝ n G G') (s : StepState n G G') (R : Finset G')
    (S : Finset G) (h : X.freeIn s R = S) (i : S) (j : ℕ) :
    X.matAt s R j ⟨i, h.symm ▸ i.property⟩ =
      matrixPartial X.b (readA X S) (readC X s.B s.m S)
        (fun x => (X.parent s.V x : Amb n)) (fun x => X.coord s.V s.q x)
        (fun x => X.mu s x) i j := by
  subst S
  exact matAt_readout X s R j i

/-- Read the full higher-insertion sum at that same site. -/
theorem fixed_matTail (X : StepOn ℝ n G G') (s : StepState n G G') (R : Finset G')
    (S : Finset G) (h : X.freeIn s R = S) (i : S)
    (hc : ‖readC X s.B s.m S * chordMat (readA X S) (fun x => X.parent s.V x)‖ < 1) :
    (∑' j, X.matAt s R (j+2) ⟨i,h.symm ▸ i.property⟩) =
      matrixTotal X.b (readA X S) (readC X s.B s.m S)
        (fun x => (X.parent s.V x : Amb n)) (fun x => X.coord s.V s.q x) (fun x => X.mu s x) i -
      matrixPartial X.b (readA X S) (readC X s.B s.m S)
        (fun x => (X.parent s.V x : Amb n)) (fun x => X.coord s.V s.q x) (fun x => X.mu s x) i 0 -
      matrixPartial X.b (readA X S) (readC X s.B s.m S)
        (fun x => (X.parent s.V x : Amb n)) (fun x => X.coord s.V s.q x)
        (fun x => X.mu s x) i 1 := by
  subst S
  exact matTail_readout X s R i hc

/-- The spin-dependent portion of the residual at fixed indices. -/
@[expose] noncomputable def fixed_direct (X : StepOn ℝ n G G') (s : StepState n G G')
    (S : Finset G) (v : S → Amb n) (i : S) : ℝ :=
  X.b/2 * ∑ y, (readH X s.B s.m S-readA X S) i y * inner ℝ (v i) (v y)

/-- The residual decomposition transported along the common index equality. -/
theorem fixed_resAt (X : StepOn ℝ n G G') (s : StepState n G G') (R : Finset G')
    (S : Finset G) (h : X.freeIn s R = S) (i : S)
    (hA : ‖readC X s.B s.m S * chordMat (readA X S) (fun x => X.parent s.V x)‖ < 1)
    (hH : ‖readC X s.B s.m S * chordMat (readH X s.B s.m S) (fun x => X.parent s.V x)‖ < 1) :
    X.resAt s R ⟨i,h.symm ▸ i.property⟩ =
      residualScalar X s R ⟨i,h.symm ▸ i.property⟩ +
      (matrixTotal X.b (readH X s.B s.m S) (readC X s.B s.m S)
        (fun x => (X.parent s.V x : Amb n)) (fun x => X.coord s.V s.q x) (fun x => X.mu s x) i -
       matrixTotal X.b (readA X S) (readC X s.B s.m S)
        (fun x => (X.parent s.V x : Amb n)) (fun x => X.coord s.V s.q x) (fun x => X.mu s x) i) +
      (fixed_direct X s S (fun x => X.coord s.V s.q x) i -
        fixed_direct X s S (fun x => X.mu s x) i) := by
  subst S
  exact resAt_readout X s R i hA hH

end SigmaModel.WeightFactor


module

public import SigmaModel.Defs.Lift.One

/-!
# Common auxiliary completion (p.lift.one/error, L3993–L3995, L4018 and L4058).
-/

@[expose] public section

open scoped Matrix
namespace SigmaModel

noncomputable section

section Completion
variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ) (Y : X.Grp (i + 1))

/-- The output on the auxiliary square about `Y`, with pole `V_Y` outside the patch `S` (L4058). -/
def liftCompleteOutput (S : Finset (X.Grp (i + 1))) (V : Config (X.Grp (i + 1)) n) :
    Config ((liftAux L D.strength).Grp 1) n :=
  open Classical in
  fun j =>
    let a := (X.per (i + 1)).proj ((X.per (i + 1)).lift Y + ((liftAux L D.strength).per 1).lift j)
    if a ∈ S then V a else V Y

/-- The input on the auxiliary square, equal to its parent outside the blocks of `S`. -/
def liftCompleteInput (S : Finset (X.Grp (i + 1))) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : Config ((liftAux L D.strength).Grp 0) n :=
  open Classical in
  fun y =>
    let A := liftAux L D.strength
    let a := (X.per i).proj (D.grid.mat *ᵥ (X.per (i + 1)).lift Y + D.inputLift y)
    if (X.per i).blockOf D.grid (X.per (i + 1)) a ∈ S then q a
    else liftCompleteOutput D X i Y S V ((A.per 0).blockOf D.grid (A.per 1) y)

/-- Output sites within `s^20` fine units of `Y`. -/
def liftGluingBlocks : Finset (X.Grp (i + 1)) :=
  open Classical in
  Finset.univ.filter fun Z => (L : ℝ) * (X.per (i + 1)).dist Z Y ≤ Real.log D.strength ^ 20
end Completion

end
end SigmaModel

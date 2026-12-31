module

public import SigmaModel.Proofs.Exp.TorusWeights.Assigned
public import SigmaModel.Proofs.Exp.TorusWeights.MarkedNorm
public import SigmaModel.Proofs.Exp.TorusWeights.MarkedTests

/-! The compulsory factor on a common lift (paper L1499–L1505, L2112). -/

public section

open scoped Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

noncomputable local instance decEqMarked : DecidableEq Lattice :=
  fun a b => Classical.propDecidable (a = b)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))
local notation "s" => StepState.mk P m (V₀ V) q
local notation "s'" => StepState.mk P' m' V q'
local notation "act" => Finset.filter (fun e => StepLabel.fineMark e true ∈ C) (Y.edges P)
local notation "act'" => Finset.filter (fun e => StepLabel.fineMark e true ∈ C.image f) (X.edges P')

include h

theorem MatchedState.marked_eq : X.marked s' act' A = Y.marked s act A₀ := by
  unfold StepOn.marked
  dsimp only
  rw [h.fixed_card_eq, h.assigned_eq, h.fixed_log_eq, h.free_log_eq,
    h.markTests_eq, h.first_cutoff_eq, h.second_cutoff_eq,
    show Y.b = X.b from congrArg StepData.b h.region.folded.data]

end SigmaModel.TorusWeightsProof

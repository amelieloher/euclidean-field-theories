module

public import SigmaModel.Statements.Exp.Product

/-!
# Energy data on an active pattern (L1433–L1450)
-/

public section

namespace SigmaModel.KineticExponentIdentity

open Classical

/-- The truncated physical energy on a full active pattern. -/
@[expose] noncomputable def activeData {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (A : G' → Option Lattice) :=
  X.energyIn s.B (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)

end SigmaModel.KineticExponentIdentity

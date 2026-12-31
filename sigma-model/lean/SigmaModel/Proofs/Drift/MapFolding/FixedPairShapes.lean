module

public import SigmaModel.Proofs.Drift.MapFolding.WickProducts

/-!
# Fixed shape indices for centered products

L2435. Disjoint ordered label sets fix the partition type before the
vertex positions or decorations are specified.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

abbrev PairShape {J : Type*} [DecidableEq J] (A B : Finset J) (m : ℕ) :=
  (U : A.powerset) × (V : B.powerset) ×
    {π : Finpartition (U.val ∪ V.val) //
      IsPairing π ∧ ¬ ∀ b ∈ π.parts, b ⊆ U.val ∨ b ⊆ V.val} ×
        (Fin m ↪ ↥((A \ U.val) ∪ (B \ V.val)))

end SigmaModel.DriftMapFold

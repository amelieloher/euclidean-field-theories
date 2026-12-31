module

public import SigmaModel.Defs.Stiff.Chain

/-!
# Filler data for the stages of a chain which are not yet built

A chain (`Stiff.Chain`) carries marked stages at every level. The first prefix of the induction of
P2:L2976–3032 constrains only the first stage, so `ChainStart` needs some marked stage at all other
places. This file gives one, with empty moving sets and no hypothesis on the carriers.
-/

public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.ChainStart

/-- A marked stage with empty charts, no energy and rules which move nothing. It has no
property; it only fills the places of a chain which no estimate reads. -/
@[expose] noncomputable def fillerStage (X Y B J : Type) [DecidableEq B] [Nonempty B] [Finite J]
    (n : ℕ) : Stiff.MarkedStage X Y B J n where
  order := LinearOrder.lift' (Finite.equivFin J) (Finite.equivFin J).injective
  data :=
    { block := fun _ => Classical.arbitrary B
      obsBlock := fun _ => Classical.arbitrary B
      rules := fun _ =>
        { Mark := Unit
          markTopology := inferInstance
          markMeasurable := inferInstance
          reference := 0
          kind := fun _ => MoveKind.flow
          centre := Classical.arbitrary B
          moving := ∅
          patch := ∅
          pass := fun _ => 0
          fail := fun _ => 0
          fineMap := fun _ => Equiv.refl _
          fibreMap := fun _ _ => Equiv.refl _
          path := fun _ _ r => r }
      b := 0
      energy := fun _ => 0
      chart := ∅
      running := ∅
      output := ∅
      cutoff := fun _ _ => 0
      cutoffPatch := fun _ => ∅
      pathEquiv := fun _ _ _ => Equiv.refl _
      hasPaths := false
      budget := 0
      cap := 0 }

end SigmaModel.ChainStart

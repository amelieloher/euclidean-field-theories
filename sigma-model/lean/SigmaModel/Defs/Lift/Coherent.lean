module

public import SigmaModel.Defs.Lift.One

/-!
# Domain of the uncut coefficient (p.lift.one/construct, L3995 and L4016).
-/

@[expose] public section

open scoped RealInnerProductSpace
namespace SigmaModel

/-- The coherent domain of L4016: output coherent about `e`, inputs in the open parent charts, with
scaled coordinates at most `2 s^60`. -/
def LiftCoherentPair {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n) : Prop :=
  D.chart.IsCoherent e V ∧
    (∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n)) ∧
    ‖D.chart.coordinates q V‖ ≤ 2 * Real.log D.strength ^ 60

end SigmaModel

module

public import SigmaModel.Statements.Exp.WeightContinuity

/-! # The mixed weight on the common selection geometry (L7080–L7085). -/

public section

namespace SigmaModel.WeightLaw

open MeasureTheory

open Classical in
/-- Changing only kernel data leaves the sample and draw indices identical. -/
theorem common_weightWith {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
    (X : StepData) (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef)
    (T : Periods G) (T' : Periods G') (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G)
    (C : Finset (StepLabel G G')) (V : Config G' n) :
    let Y : StepOn 𝕜 n G G' := ⟨X,T,T',F,Kf⟩
    let Y' : StepOn 𝕜 n G G' := ⟨{X with O := O', S := S', poly := a'},T,T',F,Kf⟩
    let B := Bg.Polymer.supportUnion Y.supp C
    let m := StepOn.patternOf C
    Y.weightWith Y' C V = if Y.GoodOutput C V then
      ∑ σ : Y.drawn B m → Option Y.g.block,
        ∫ η, ∫ Z, Y.integrand B C V (Y.choice B m σ) (Y'.sample B m V η Z)
          ∂Y'.noise n B m ∂productUnif (Y.fixed B m) n
      else 0 := by
  rfl

end SigmaModel.WeightLaw

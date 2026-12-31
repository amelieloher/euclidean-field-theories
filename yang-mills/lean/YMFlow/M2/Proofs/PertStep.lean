module

public import YMFlow.M2.Proofs.PertStep.Init
public import YMFlow.M2.Proofs.PertStep.StepEnd

/-!
# x.pertstep (08:302-339, Steps 1-3 of the proof of p.perturbative)

* `PartChange` (helper `Change`): l.output identifies the block average with the series on `ℤ⁴`, x.jetform the
  reproduced expansion with the jet combination; the pairs `(j,l)` and `(h,l)` correspond.
* `PartInit` (helpers `Wilson`, `Init`): Wilson's action as a local action, and zero; x.jetform with `q = 0`.
* `PartStep` (helpers `Tools`, `StepF`, `Step`, `StepEnd`): l.graphs, l.output, l.quadratic and l.actions,
  by induction on `h`, with x.gaugeobs for the gauge invariance of the recursively defined forms.
* `PartUnique`, `PartAmh` (helper `Unique`): linearity and uniqueness of the Maxwell coefficient.
The helpers `Normal/*` are copies of M1 `Proofs/Normal/*` (namespace changed).
-/

public section

namespace YMFlow.M2.Proofs.PertStep

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Laplace.Stmt N ε K) → (_root_.YMFlow.M2.GraphsBound.Stmt N ε K) → (_root_.YMFlow.M2.Output.Stmt N ε K) → (_root_.YMFlow.M2.Actions.Stmt N) → (_root_.YMFlow.M2.QuadForm.Stmt N) → (_root_.YMFlow.M2.GaugeDiff.Stmt N) → (_root_.YMFlow.M2.JetForm.Stmt N) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.DerivNorm.Stmt N) → _root_.YMFlow.M2.PertStep.Stmt N ε K :=
  fun _ _ _ hLap hGB hO hA hQ hGD hJ hKm hD =>
    ⟨partInit hKm hJ hD, partChange hO hJ hGB hD, partStep hLap hGB hO hA hQ hGD hJ hKm hD,
      partUnique hLap hO hJ hGB hD, partAmh hO hJ hGB hD⟩

end YMFlow.M2.Proofs.PertStep

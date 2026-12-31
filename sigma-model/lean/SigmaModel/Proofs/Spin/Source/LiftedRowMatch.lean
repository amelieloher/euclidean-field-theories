module

public import SigmaModel.Proofs.Spin.Source.RestoredPrediction
public import SigmaModel.Proofs.Spin.Source.OutputAgreement

/-!
# Comparison of the actual lifted input and output rows
L3491–L3493. The proof uses the same labelled output field as the
prediction point and restores each cut row at the specified centre.
The estimate applies to the chart coordinates and their velocities.
-/

public section

namespace SigmaModel.SpinSource

open SpinContraction ObsTorus ObsFold
open scoped Matrix

/-- The input sharp row acting on the realized folded prediction and
the output sharp row acting on the full lifted window have a common
exponential error bound. -/
theorem lifted_prediction_match {L r r' n : ℕ} [NeZero L] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : SpinAuxiliary L r n) (g : StepGrid)
    (hPQ : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (K : Lattice → Lattice → ℝ) (hK : AbsBound K)
    (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ i, ∑' j, |K i j| ≤ R)
    (ht : ∀ x Y Z, K (x + g.mat *ᵥ Z) (Y + Z) = K x Y)
    (hfold : D.ops.pred = foldKernel ((spinAux L r).per 0).lift
      ((spinAux L r).per 1).proj K)
    (o : Lattice) (x : spinWindow o r) (hx : x.1 = o)
    (Y : spinWindow (g.index o) r') (hY : Y.1 = g.index o)
    (hS : ∀ y : (spinAux L r).Grp 1,
      g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow (g.index o) r')
    (hr : 2 * L ≤ r)
    (p p' : Lattice → ℝ) (c C : ℝ) (hc : 0 < c)
    (hp : StarLe c o p C) (hp' : StarLe c (g.index o) p' C)
    (hcomp : ∀ j, p' j = ∑' i, p i * K i j)
    (F : spinWindow (g.index o) r' → E) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ y, ‖F y‖ ≤ B) :
    let w := F ∘ liftedOutputLabel (g.index o) hS
    let u := fun z : spinWindow o r => ∑ y, D.ops.pred (inputLabel g o z.1) y • w y
    ‖(∑ z : spinWindow o r, spinSharp x r p z • u z) -
      (∑ z : spinWindow (g.index o) r', spinSharp Y r' p' z • F z)‖ ≤
      2 * (R * B) * (C * Real.exp (-c * (r / 10))) +
        2 * B * (C * Real.exp (-c * ((r : ℝ) / (2 * L)))) +
        2 * B * (C * Real.exp (-c * (r' / 10))) := by
  classical
  intro w u
  let O := g.index o
  let Q := (spinAux L r).per 1
  let S' := spinWindow O r'
  let F' (y : Lattice) := if hy : y ∈ S' then F ⟨y,hy⟩ else F Y
  have hF' (y : Lattice) : ‖F' y‖ ≤ B := by
    unfold F'
    split <;> exact hF _
  have hread (y : S') : F' y.1 = F y := dite_eq_left y.property
  have hread' (y : (spinAux L r).Grp 1) : w y = F' (O + Q.lift y) := by
    change F (liftedOutputLabel (g.index o) hS y) =
      (if h : O + Q.lift y ∈ S' then F ⟨_, h⟩ else F Y)
    rw [dite_eq_left (hS y)]
    rfl
  have heq (y : Lattice) (hy : y ∈ spinWindow O (r / L)) :
      w (Q.proj (y - O)) = F' y := by
    rw [hread']
    exact aux_output_field_agreement O F' y hy
  have H := restored_prediction_match ((spinAux L r).per 0) Q hPQ K hK R hR hrow ht
    o O x Y hx hY p p' c C hc hp hp' hcomp w F' B hB (fun y => hF _) hF'
    (spinWindow O (r / L)) ((r : ℝ) / (2 * L)) (output_omitted_distance hr O) heq
  dsimp only at H
  simp_rw [hread] at H
  dsimp only [u]
  rw [hfold]
  exact H

end SigmaModel.SpinSource

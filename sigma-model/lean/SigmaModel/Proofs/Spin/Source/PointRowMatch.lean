module

public import SigmaModel.Proofs.Spin.Source.LiftedRowMatch
public import SigmaModel.Proofs.Spin.Source.PointRows
public import SigmaModel.Proofs.Spin.Source.FullOutputBounds
public import SigmaModel.Proofs.Spin.Source.ExpectedLeading
public import SigmaModel.Proofs.Spin.Contraction.PointRows

/-!
# The actual fine and output tangent rows
L3491–L3493. The row match for ambient fields gives the same match
for the ordered-polynomial tangent readout.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction ObsTorus ObsFold SpinActionExpansion
open scoped Matrix

/-- The projected coordinate row of a field is the projection of its weighted mean. -/
theorem projected_row_field {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (p : X → ℝ)
    (F : X → Amb n) :
    projectedRowCLM e p (fun j => F j.1 j.2) = spinProj (e : Amb n) (∑ x, p x • F x) := by
  rw [projectedRowCLM_apply]
  congr 1
  ext j
  simp [coordinateRow]

/-- The fine mean and displacement are the actual folded prediction of the full-window
scaled tangent fields. -/
theorem point_row_match {L r r' n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n) (g : StepGrid) (o : Lattice)
    (x : spinWindow o r) (hx : x.1 = o)
    (Y : spinWindow (g.index o) r') (hY : Y.1 = g.index o)
    (hS : ∀ y : (spinAux L r).Grp 1,
      g.index o + ((spinAux L r).per 1).lift y ∈ spinWindow (g.index o) r')
    (V : Config (spinWindow (g.index o) r') n) (b' J : ℝ)
    (hPQ : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (K : Lattice → Lattice → ℝ) (hK : AbsBound K) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ i, ∑' j, |K i j| ≤ R)
    (ht : ∀ x Y Z, K (x + g.mat *ᵥ Z) (Y + Z) = K x Y)
    (hfold : D.ops.pred = foldKernel ((spinAux L r).per 0).lift ((spinAux L r).per 1).proj K)
    (hr : 2 * L ≤ r)
    (p p' : Lattice → ℝ) (c C : ℝ) (hc : 0 < c)
    (hp : StarLe c o p C) (hp' : StarLe c (g.index o) p' C)
    (hcomp : ∀ j, p' j = ∑' i, p i * K i j)
    (q : (spinAux L r).Grp 0 → ℝ)
    (hread : ∀ f : (spinAux L r).Grp 0 → Amb n, (∑ j, q j • f j) =
      ∑ i : spinWindow o r, spinSharp x r p i • f (inputLabel g o i.1))
    (B : ℝ) (hB : 0 ≤ B)
    (u : spinWindow (g.index o) r' → Amb n)
    (hF : ∀ y, ‖(spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (V y : Amb n)‖ ≤ B)
    (hH : ∀ y, ‖(spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (u y)‖ ≤ B) :
    let P : PredictionPoint L r n (spinWindow o r) (spinWindow (g.index o) r') :=
      ⟨D,g,o,x,Y,J,b',hS,V⟩
    let e := P.pole
    let q' := spinSharp Y r' p'
    let w := fullCoords e (spinNoise D.b) (ambientConfig V)
    let h := fullCoords e (spinNoise D.b) u
    let δ := 2 * (R * B) * (C * Real.exp (-c * (r / 10))) +
      2 * B * (C * Real.exp (-c * ((r : ℝ) / (2 * L)))) +
      2 * B * (C * Real.exp (-c * (r' / 10)))
    ‖projectedRowCLM e q P.mean - projectedRowCLM e q' w‖ ≤ δ ∧
    ‖projectedRowCLM e q (P.translated u) - projectedRowCLM e q' h‖ ≤ δ := by
  intro P e q' w h δ
  have he : e = V Y := P.pole_eq hY
  let F := fun y => (spinNoise D.b)⁻¹ • spinProj (e : Amb n) (V y : Amb n)
  let H := fun y => (spinNoise D.b)⁻¹ • spinProj (e : Amb n) (u y)
  have hF' : ∀ y, ‖F y‖ ≤ B := by simpa [F, he] using hF
  have hH' : ∀ y, ‖H y‖ ≤ B := by simpa [H, he] using hH
  have hmean (j : _) : P.meanAt j = ∑ y, D.ops.pred j y • F (P.outLabel y) :=
    mean_vector D P.output j
  have hdir (j : _) : P.translatedAt u j = ∑ y, D.ops.pred j y • H (P.outLabel y) :=
    coordinatePrediction_vector D (P.dirAt u) j
  have hmean' : P.mean = fun j => P.meanAt j.1 j.2 := rfl
  have hdir' : P.translated u = fun j => P.translatedAt u j.1 j.2 := rfl
  have hproj (a b : Amb n) : ‖spinProj (e : Amb n) a - spinProj (e : Amb n) b‖ ≤ ‖a - b‖ := by
    rw [← chartTangentCLM_apply, ← chartTangentCLM_apply, ← map_sub, chartTangentCLM_apply]
    exact SpinContraction.spinProj_norm_le e _
  constructor
  · rw [hmean', projected_row_field, show w = fun j => F j.1 j.2 from rfl, projected_row_field,
      hread]
    refine (hproj _ _).trans ?_
    simp_rw [hmean]
    exact lifted_prediction_match D g hPQ K hK R hR hrow ht hfold o x hx Y hY hS hr
      p p' c C hc hp hp' hcomp F B hB hF'
  · rw [hdir', projected_row_field, show h = fun j => H j.1 j.2 from rfl, projected_row_field,
      hread]
    refine (hproj _ _).trans ?_
    simp_rw [hdir]
    exact lifted_prediction_match D g hPQ K hK R hR hrow ht hfold o x hx Y hY hS hr
      p p' c C hc hp hp' hcomp H B hB hH'

end SigmaModel.SpinSource

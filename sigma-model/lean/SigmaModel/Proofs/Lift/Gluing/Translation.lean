module

public import SigmaModel.Proofs.Lift.Gluing.Action
public import SigmaModel.Proofs.Lift.Gluing.Cost
public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry
public import SigmaModel.Proofs.Lift.Gluing.UncutRelabel
public import SigmaModel.Proofs.Step.Symmetry.FoldMove
public import SigmaModel.Proofs.Tools.Kernels.NormalEquations
public import SigmaModel.Proofs.Tools.Kernels.Folding
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-! Translation covariance of the auxiliary lift (L4016–L4018). -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open LiftGluingTools

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

omit [NeZero L] in
theorem truncated_translate {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hc : D.grid.IsCovariance D.form D.covariance) (x Y a : Lattice) :
    liftTruncatedPred D.grid D.covariance (Real.log D.strength)
      (x + D.grid.mat *ᵥ a) (Y + a) =
      liftTruncatedPred D.grid D.covariance (Real.log D.strength) x Y := by
  classical
  let g := D.grid
  let C := D.covariance
  let s := Real.log D.strength
  have hpred := DriftSchur.prediction_translate hg.lawful (ObsFold.precision_abs hg hf) hc
  have hkeep (Z : Lattice) :
      (if g.centreDist (x + g.mat *ᵥ a) (Z + a) ≤ s ^ 6 then
        g.pred C (x + g.mat *ᵥ a) (Z + a) else 0) =
      if g.centreDist x Z ≤ s ^ 6 then g.pred C x Z else 0 := by
    rw [LiftFlat.centreDist_shift, hpred]
  unfold liftTruncatedPred
  dsimp only
  rw [hkeep Y, hg.lawful.index_add]
  have hsum :
      (∑' Z, if g.centreDist (x + g.mat *ᵥ a) Z ≤ s ^ 6 then
        g.pred C (x + g.mat *ᵥ a) Z else 0) =
      ∑' Z, if g.centreDist x Z ≤ s ^ 6 then g.pred C x Z else 0 := by
    rw [← (Equiv.addRight a).tsum_eq]
    exact tsum_congr hkeep
  rw [hsum]
  simp [g, C, s]

/-- Parent blocks translate with the coarse displacement. -/
theorem parent_translate {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g : StepGrid} (T : Periods G) (U : Periods H) (hg : g.IsLawful)
    (hc : T.IsCoarse g U) (x : G) (a : Lattice) :
    T.blockOf g U (x + T.proj (g.mat *ᵥ a)) = T.blockOf g U x + U.proj a := by
  have he : x + T.proj (g.mat *ᵥ a) = T.proj (T.lift x + g.mat *ᵥ a) := by
    rw [map_add, T.proj_lift]
  rw [he, Tools.blockOf_proj hg hc, hg.index_add, map_add]
  rfl

private theorem chart_translate {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hs : 3 ≤ 1 + Real.log D.strength)
    (hc : ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1))
    (a : Lattice) :
    let X := liftAux L D.strength
    let e := Equiv.addRight ((X.per 0).proj (D.grid.mat *ᵥ a))
    let p := Equiv.addRight ((X.per 1).proj a)
    ChartRelabel D.chart e p := by
  intro X e p
  let T := X.per 0
  let U := X.per 1
  let S := StepSymmetry.fineShift T U hg.lawful hc
  let R := StepSymmetry.coarseShift U
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (parent_translate T U hg.lawful hc x a).symm
  · ext x y
    exact S.fold_shift S (convKer (spinActionKernel (1 + Real.log D.strength) D.form))
      (fun z x y => by simp [S, StepSymmetry.fineShift, convKer]) a x y
  · ext Y x
    exact R.fold_shift S D.grid.avg (fun z Y x => ObsFold.avg_translate D.grid z Y x) a Y x
  · intro q
    exact action_translate D hf hs T q (T.proj (D.grid.mat *ᵥ a))
  · intro q V
    change -Real.log (X.locTransition (fun _ => D.grid) (fun _ => D.strength) 0
      (q ∘ e) (V ∘ p)) = _
    rw [cost_translate X 0 hc D.strength q V a]
    rfl

theorem uncut_translate {A : ℕ → ℝ} {F : FormClass}
    (hg : D.grid.IsRegular A) (hf : IsForm F D.form)
    (hcov : D.grid.IsCovariance D.form D.covariance)
    (hs : 3 ≤ 1 + Real.log D.strength)
    (hc : ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1))
    (a : Lattice) (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (x : LiftLabel ((liftAux L D.strength).Grp 0) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) :
    let X := liftAux L D.strength
    let e := Equiv.addRight ((X.per 0).proj (D.grid.mat *ᵥ a))
    let p := Equiv.addRight ((X.per 1).proj a)
    D.uncutCorrection (q ∘ e) (V ∘ p) x α =
      D.uncutCorrection q V (e x.1, x.2) (p α.1, α.2) := by
  classical
  intro X e p
  apply correction_relabel D (chart_translate D hg hf hs hc a)
  intro q V x α
  have he := Tools.foldKernel_covariant hc
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength))
    (truncated_translate D hg hf hcov) x.1 α.1 a
  simp only [LiftStepData.chartPrediction, liftPlaneKernel, Matrix.of_apply]
  rw [← he]
  rfl

end SigmaModel.LiftGluingProof

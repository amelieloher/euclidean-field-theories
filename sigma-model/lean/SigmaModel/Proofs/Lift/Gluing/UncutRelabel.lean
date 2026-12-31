module

public import SigmaModel.Defs.Lift.One
public import SigmaModel.Proofs.Lift.Gluing.ChartRelabel
public import SigmaModel.Proofs.Lift.Gluing.GaussianReindex
public import SigmaModel.Proofs.Lift.Gluing.JointDiv

/-! Relabelling the uncut lift before the common-completion comparison, L4016–L4018. -/

public section

open scoped Matrix

namespace SigmaModel.LiftGluingProof

open LiftGluingTools Classical

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)





variable {e : Equiv.Perm ((liftAux L D.strength).Grp 0)}
  {p : Equiv.Perm ((liftAux L D.strength).Grp 1)}

/-- The source label can be permuted together with the parent chart and prediction. -/
theorem source_relabel (h : ChartRelabel D.chart e p)
    (hP : ∀ q V x α, D.chartPrediction (q ∘ e) (V ∘ p) x α =
      D.chartPrediction q V (e x.1, x.2) (p α.1, α.2))
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (z : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) :
    D.uncutSource (V ∘ p) α (z ∘ ChartRelabel.coordsPerm e n) =
      D.uncutSource V (p α.1, α.2) z := by
  classical
  let S := fun q V => D.chart.action q + D.chart.cost q V
  have hs (q : Config ((liftAux L D.strength).Grp 0) n)
      (V : Config ((liftAux L D.strength).Grp 1) n) :
      S (q ∘ e) (V ∘ p) = S q V := by
    unfold S
    rw [h.action, h.cost]
  change liftJointDiv S D.chartPrediction (Pi.single α 1)
    (D.chart.read (V ∘ p) (z ∘ ChartRelabel.coordsPerm e n)) (V ∘ p) =
    liftJointDiv S D.chartPrediction (Pi.single (p α.1, α.2) 1) (D.chart.read V z) V
  rw [h.read]
  convert jointDiv_relabel e p S D.chartPrediction hs hP (D.chart.read V z) V α using 1 <;>
    congr 2 <;> apply Subsingleton.elim

/-- The complete uncut correction is covariant under any relabelling of the chart which also
preserves its free prediction. The Gaussian integral is transported as a measure. -/
theorem correction_relabel (h : ChartRelabel D.chart e p)
    (hP : ∀ q V x α, D.chartPrediction (q ∘ e) (V ∘ p) x α =
      D.chartPrediction q V (e x.1, x.2) (p α.1, α.2))
    (q : Config ((liftAux L D.strength).Grp 0) n) (V : Config ((liftAux L D.strength).Grp 1) n)
    (x : LiftLabel ((liftAux L D.strength).Grp 0) n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n) :
    D.uncutCorrection (q ∘ e) (V ∘ p) x α =
      D.uncutCorrection q V (e x.1, x.2) (p α.1, α.2) := by
  let a := ChartRelabel.coordsPerm e n
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let W := D.chart.perturbation V
  let f := fun z => D.uncutSource V (p α.1, α.2) z -
    D.uncutSource V (p α.1, α.2) 0
  let z := D.chart.coordinates q V
  have hP' : liftGaussianCov (Real.log D.strength) D.upper
      (D.chart.precision (V ∘ p)) = P.submatrix a a := by
    rw [h.precision, cov_reindex]
  have hm : liftGaussianMean (P.submatrix a a) (D.chart.drift (V ∘ p)) = m ∘ a := by
    rw [h.drift, mean_reindex]
  have hW' : D.chart.perturbation (V ∘ p) = fun y => W (y ∘ a.symm) := by
    funext y
    have h' := h.perturbation V (y ∘ a.symm)
    change D.chart.perturbation (V ∘ p) ((y ∘ a.symm) ∘ a) = W (y ∘ a.symm) at h'
    simpa [Function.comp_assoc] using h'
  have hf' : (fun y => D.uncutSource (V ∘ p) α y - D.uncutSource (V ∘ p) α 0) =
      fun y => f (y ∘ a.symm) := by
    have hz := source_relabel D h hP V α 0
    change D.uncutSource (V ∘ p) α
      ((0 : LiftChart.Coord ((liftAux L D.strength).Grp 0) n → ℝ) ∘ a) = _ at hz
    have hz' : ((0 : (LiftChart.Coord ((liftAux L D.strength).Grp 0) n) → ℝ) ∘ a) = 0 := rfl
    rw [hz'] at hz
    funext y
    have hy := source_relabel D h hP V α (y ∘ a.symm)
    change D.uncutSource (V ∘ p) α ((y ∘ a.symm) ∘ a) = _ at hy
    have hey : (y ∘ a.symm) ∘ a = y := by funext i; simp
    rw [hey] at hy
    simp only [hy, hz, f]
  have hread : (fun y => D.chart.openRead (V ∘ p) y x.1) =
      fun y => D.chart.openRead V (y ∘ a.symm) (e x.1) := by
    funext y
    have hh := h.openRead V (y ∘ a.symm) x.1
    change D.chart.openRead (V ∘ p) ((y ∘ a.symm) ∘ a) x.1 = _ at hh
    simpa [Function.comp_assoc] using hh
  have hw : liftInverseScalar (P.submatrix a a) (m ∘ a)
      (fun y => W (y ∘ a.symm)) (fun y => f (y ∘ a.symm)) D.order (z ∘ a) =
      liftInverseScalar P m W f D.order z ∘ a := by
    funext i
    exact spinInverse_reindex a P m W f D.order z i
  unfold LiftStepData.uncutCorrection
  dsimp only
  rw [hP', hm, h.coordinates, hW', hf', hread]
  change liftPlaneCoord x.2 (Bg.spinGenerator (q (e x.1))
    (-(fderiv ℝ (fun y => D.chart.openRead V (y ∘ a.symm) (e x.1))
      (z ∘ a) (liftInverseScalar (P.submatrix a a) (m ∘ a)
        (fun y => W (y ∘ a.symm)) (fun y => f (y ∘ a.symm)) D.order (z ∘ a))))) = _
  rw [hw]
  have he := fderiv_reindex (E := Amb n) a (fun y => D.chart.openRead V y (e x.1))
    z (liftInverseScalar P m W f D.order z)
  rw [he]

end SigmaModel.LiftGluingProof


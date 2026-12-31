module

public import SigmaModel.Proofs.Pin.UncutLocal.Reindex
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra

/-! Whole-block translation of the uncut pin tensor, L4517–L4522. -/

public section

open scoped Matrix
namespace SigmaModel.PinUncutLocal

open LiftGluingTools LiftGluingProof

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev FineSite := (liftAux L D.strength).Grp 0
abbrev CoarseSite := (liftAux L D.strength).Grp 1
abbrev RawCoord := LiftChart.Coord (FineSite D) n

variable {e : Equiv.Perm (FineSite D)} {p : Equiv.Perm (CoarseSite D)}
variable (h : ChartRelabel D.chart e p) (hU : KernelRelabel D.uncut e p)

include h hU in
theorem chartSource_relabel (V : Config (CoarseSite D) n) (S : PinSource (CoarseSite D) n)
    (z : (RawCoord D) → ℝ) (i : (RawCoord D)) :
    D.pinChartSource (V ∘ p) S (z ∘ ChartRelabel.coordsPerm e n) i =
      D.pinChartSource V (sourcePerm p S) z (ChartRelabel.coordsPerm e n i) := by
  unfold LiftStepData.pinChartSource
  rw [h.read, hU.source, generator_reindex]
  change ((spinNoise D.strength)⁻¹ • Bg.spinProj
    (V (p (D.chart.parent i.1)) : Amb n) _ : Amb n) i.2 = _
  rw [h.parent]
  rfl

include h hU in
theorem chartInverse_relabel (V : Config (CoarseSite D) n) (S : PinSource (CoarseSite D) n)
    (z : (RawCoord D) → ℝ) (J : ℕ) (i j : (RawCoord D)) :
    D.pinChartInverse J (V ∘ p) S (z ∘ ChartRelabel.coordsPerm e n) i j =
      D.pinChartInverse J V (sourcePerm p S) z
        (ChartRelabel.coordsPerm e n i) (ChartRelabel.coordsPerm e n j) := by
  classical
  let a := ChartRelabel.coordsPerm e n
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let W := D.chart.perturbation V
  let F := D.pinChartSource V (sourcePerm p S)
  have hp : liftGaussianCov (Real.log D.strength) D.upper
      (D.chart.precision (V ∘ p)) = P.submatrix a a := by
    rw [h.precision, cov_reindex]
  have hm : liftGaussianMean (P.submatrix a a) (D.chart.drift (V ∘ p)) = m ∘ a := by
    rw [h.drift, mean_reindex]
  have hW : D.chart.perturbation (V ∘ p) = fun y => W (y ∘ a.symm) := by
    funext y
    have he := h.perturbation V (y ∘ a.symm)
    change D.chart.perturbation (V ∘ p) ((y ∘ a.symm) ∘ a) = W (y ∘ a.symm) at he
    simpa [Function.comp_assoc] using he
  have hF : D.pinChartSource (V ∘ p) S = fun y => F (y ∘ a.symm) ∘ a := by
    funext y k
    have he := chartSource_relabel D h hU V S (y ∘ a.symm) k
    change D.pinChartSource (V ∘ p) S ((y ∘ a.symm) ∘ a) k =
      F (y ∘ a.symm) (a k) at he
    simpa [Function.comp_assoc] using he
  unfold LiftStepData.pinChartInverse
  dsimp only
  rw [hp, hm, hW, hF]
  exact vectorInverse_reindex a P m W F J z i j

include h in
theorem chartColumn_relabel (q : Config (FineSite D) n) (V : Config (CoarseSite D) n)
    (x : LiftLabel (FineSite D) n) (i : (RawCoord D)) :
    liftPlaneCoord x.2 (Bg.spinGenerator ((q ∘ e) x.1)
      (fderiv ℝ (fun w => D.chart.openRead (V ∘ p) w x.1)
        (D.chart.coordinates (q ∘ e) (V ∘ p)) (Pi.single i 1))) =
      liftPlaneCoord x.2 (Bg.spinGenerator (q (e x.1))
      (fderiv ℝ (fun w => D.chart.openRead V w (e x.1)) (D.chart.coordinates q V)
        (Pi.single (ChartRelabel.coordsPerm e n i) 1))) := by
  classical
  let a := ChartRelabel.coordsPerm e n
  have he : (fun w => D.chart.openRead (V ∘ p) w x.1) =
      fun w => D.chart.openRead V (w ∘ a.symm) (e x.1) := by
    funext w
    have hh := h.openRead V (w ∘ a.symm) x.1
    change D.chart.openRead (V ∘ p) ((w ∘ a.symm) ∘ a) x.1 = _ at hh
    simpa [Function.comp_assoc] using hh
  have hi : Pi.single i (1 : ℝ) = Pi.single (a i) 1 ∘ a := by
    funext j
    simp only [Pi.single_apply, Function.comp_apply, Equiv.apply_eq_iff_eq]
  rw [he, h.coordinates, hi]
  exact congrArg (fun w => liftPlaneCoord x.2 (Bg.spinGenerator (q (e x.1)) w))
    (fderiv_reindex a (fun w => D.chart.openRead V w (e x.1))
      (D.chart.coordinates q V) (Pi.single (a i) 1))

include h hU in
theorem uncut_relabel (q : Config (FineSite D) n) (V : Config (CoarseSite D) n)
    (S : PinSource (CoarseSite D) n) (J : ℕ) (x y : LiftLabel (FineSite D) n) :
    D.pinUncutTensor J (q ∘ e) (V ∘ p) S x y =
      D.pinUncutTensor J q V (sourcePerm p S) (labelPerm e n x) (labelPerm e n y) := by
  classical
  unfold LiftStepData.pinUncutTensor
  simp only [CostLiftTwo.tensor_entry, Matrix.of_apply]
  apply Fintype.sum_equiv (ChartRelabel.coordsPerm e n)
  intro i
  apply Fintype.sum_equiv (ChartRelabel.coordsPerm e n)
  intro j
  rw [chartColumn_relabel D h q V x i, chartColumn_relabel D h q V y j, h.coordinates,
    chartInverse_relabel D h hU]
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
    (Z : CoarseSite D) (q : Config (FineSite D) n) (V : Config (CoarseSite D) n)
    (S : PinSource (CoarseSite D) n) (J : ℕ) (x y : LiftLabel (FineSite D) n) :
    let X := liftAux L D.strength
    let a := (X.per 0).proj (D.grid.mat *ᵥ (X.per 1).lift Z)
    D.pinUncutTensor J (fun u => q (u+a)) (fun Y => V (Y+Z)) S x y =
      D.pinUncutTensor J q V (pinSourceShift Z S) (x.1+a,x.2) (y.1+a,y.2) := by
  classical
  intro X a
  let d := (X.per 1).lift Z
  let e := Equiv.addRight a
  let p := Equiv.addRight ((X.per 1).proj d)
  have hp : (X.per 1).proj d = Z := (X.per 1).proj_lift Z
  have hchart : ChartRelabel D.chart e p := chart_translate D hg hf hs hc d
  have hU : KernelRelabel D.uncut e p := by
    constructor
    intro q V x α
    have hcor := LiftGluingProof.uncut_translate D hg hf hcov hs hc d q V x α
    have hpred := Tools.foldKernel_covariant hc
      (liftTruncatedPred D.grid D.covariance (Real.log D.strength))
      (truncated_translate D hg hf hcov) x.1 α.1 d
    simp only [LiftStepData.uncut, Matrix.add_apply, LiftStepData.chartPrediction,
      liftPlaneKernel, Matrix.of_apply]
    change (if x.2 = α.2 then _ else 0) + _ = (if x.2 = α.2 then _ else 0) + _
    rw [hpred] at *
    have he' : ((labelPerm e n) x).1 = x.1 + a := rfl
    have hp' : ((labelPerm p n) α).1 = α.1 + (X.per 1).proj d := rfl
    rw [he', hp']
    have hpred' := Tools.foldKernel_covariant hc
      (liftTruncatedPred D.grid D.covariance (Real.log D.strength))
      (truncated_translate D hg hf hcov) x.1 α.1 d
    rw [hpred']
    exact congrArg (fun r => (if x.2 = α.2 then _ else 0) + r) hcor
  have hrel := uncut_relabel D hchart hU q V S J x y
  have he : sourcePerm p S = pinSourceShift Z S := by
    cases S with
    | inl a => rcases a with ⟨u,τ⟩; simp [sourcePerm, pinSourceShift, p, hp]
    | inr a =>
      rcases a with ⟨⟨u,τ⟩,⟨v,σ⟩⟩
      simp [sourcePerm, pinSourceShift, p, hp]
  rw [he] at hrel
  have hv : V ∘ p = fun Y => V (Y+Z) := by funext Y; simp [p, hp]
  rw [hv] at hrel
  exact hrel

end SigmaModel.PinUncutLocal




module

public import SigmaModel.Proofs.Exp.WeightLaw.PrecisionDifference
public import SigmaModel.Proofs.Exp.WeightLaw.KernelDifference
public import SigmaModel.Proofs.Exp.ReferenceWindows.Precision
public import SigmaModel.Proofs.Exp.Energy.KernelCut
public import SigmaModel.Statements.Count.Families

/-! # Uniform differences of the folded regional precision (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

open ObsFold ObsTorus

private theorem cut_root_abs_bound (g : StepGrid) (s : ℝ) (O : StepOps Lattice Lattice)
    {c B : ℝ} (hc : 0 ≤ c)
    (h : KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c O.root B B) :
    KernelLe (fun _ _ => 0) 0 (O.cut g s).root B B := by
  have h' := kernelLe_mono (fun _ _ => euclNorm_nonneg _) hc le_rfl le_rfl h
  apply EnergyLowerAt.kernel_bound_of_domination
    (show KernelLe (fun _ _ => 0) 0 O.root B B by
      simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] using h')
  intro e f
  classical
  simp only [StepOps.cut]
  split <;> simp

private theorem cut_root_abs_difference (g : StepGrid) (s : ℝ) (O U : StepOps Lattice Lattice)
    {a t : ℝ} (ha : 0 ≤ a) {β β' : EdgeCoef} (hO : O.root = edgeKer β)
    (hU : U.root = edgeKer β') (h : β.DistLe β' a t) :
    KernelLe (fun _ _ => 0) 0 (fun e f => (O.cut g s).root e f - (U.cut g s).root e f) t t := by
  have h' := edgeKer_kernelLe h
  rw [← hO, ← hU] at h'
  have h'' := kernelLe_mono (fun _ _ => euclNorm_nonneg _) ha le_rfl le_rfl h'
  apply EnergyLowerAt.kernel_bound_of_domination
    (show KernelLe (fun _ _ => 0) 0 (fun e f => O.root e f - U.root e f) t t by
      simpa only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] using h'')
  intro e f
  classical
  simp only [StepOps.cut]
  split <;> simp_all

/-- The common average contributes no precision difference. The truncated root difference
is bounded on the quotient by its plane absolute row difference. -/
theorem precision_difference (c₀ B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {G G' : Type} [AddCommGroup G] [AddCommGroup G']
      (T : Periods G) (T' : Periods G') (g : StepGrid) (s : ℝ)
      (_ : g.IsLawful) (_ : T.IsCoarse g T') (O U : StepOps Lattice Lattice)
      (β β' : EdgeCoef) (_ : O.root = edgeKer β) (_ : U.root = edgeKer β')
      (_ : O.avg = g.avg) (_ : U.avg = g.avg) (a c t : ℝ),
      0 ≤ a → 0 ≤ c → 0 ≤ t →
      KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c O.root B B →
      KernelLe (fun e f : EdgeOf Lattice => euclNorm (e.1-f.1)) c U.root B B →
      β.DistLe β' a t →
      ∀ x y : G, ‖((O.cut g s).fold T T').gram T.step c₀ x y -
        ((U.cut g s).fold T T').gram T.step c₀ x y‖ ≤ K*t := by
  obtain ⟨R,C,hR,hC,hgrad⟩ := grad_abs
  let rD := √c₀ * R + B*R
  let cD := √c₀ * C + B*C
  let K := 1 + C*rD + cD*R
  have hrD : 0 ≤ rD := by dsimp [rD]; positivity
  have hcD : 0 ≤ cD := by dsimp [cD]; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro G G' _ _ T T' g s hg hco O U β β' hO hU havg havg' a c t ha hc ht hA hU' hNear x y
  let D := rowKer unitStep c₀ (O.cut g s).root
  let D' := rowKer unitStep c₀ (U.cut g s).root
  have hE := cut_root_abs_bound g s O hc hA
  have hE' := cut_root_abs_bound g s U hc hU'
  have hDiff := cut_root_abs_difference g s O U ha hO hU hNear
  have hD : KernelLe (fun _ _ => 0) 0 D rD cD :=
    row_kernel_bound unitStep c₀ _ hR hC hB hgrad hE
  have hD' : KernelLe (fun _ _ => 0) 0 D' rD cD :=
    row_kernel_bound unitStep c₀ _ hR hC hB hgrad hE'
  have hDD := row_kernel_difference unitStep c₀ _ _ hR hC hB ht hgrad hE hE' hDiff
  have hGram := gram_difference_bound D D' hrD hcD (mul_nonneg ht hR) (mul_nonneg ht hC)
    hD hD' hDD
  let A := (O.cut g s).gram unitStep c₀
  let A' := (U.cut g s).gram unitStep c₀
  have he : (fun x y => A x y - A' x y) =
      fun x y => kerMul (kerT D) D x y - kerMul (kerT D') D' x y := by
    funext x y
    simp only [A,A',StepOps.gram,StepOps.cut, havg,havg',D,D']
    ring
  have hdiffRow : (∑' z, ‖A (T.lift x) z - A' (T.lift x) z‖) ≤ K*t := by
    have h : KernelLe (fun _ _ => 0) 0 (fun x y => A x y - A' x y)
        (t*C*rD+cD*(t*R)) (t*R*cD+rD*(t*C)) := he.symm ▸ hGram
    have hh := (h.1 (T.lift x)).2
    simp only [zero_mul, Real.exp_zero, one_mul] at hh
    exact hh.trans (by dsimp [K]; nlinarith)
  have hAbs : AbsBound O.root := AbsBound.of_weighted hc
    (fun _ _ => euclNorm_nonneg _) hA
  have hAbs' : AbsBound U.root := AbsBound.of_weighted hc
    (fun _ _ => euclNorm_nonneg _) hU'
  have hAD : AbsBound D := ⟨rD,cD,hrD,hcD,hD⟩
  have hAD' : AbsBound D' := ⟨rD,cD,hrD,hcD,hD'⟩
  have hAvg : AbsBound g.avg := avg_abs_lawful hg
  have hAA : AbsBound A := by
    unfold A StepOps.gram
    change AbsBound (fun x y => kerMul (kerT D) D x y +
      kerMul (kerT O.avg) O.avg x y)
    rw [havg]
    exact ((hAD.transpose.mul hAD).2).add (hAvg.transpose.mul hAvg).2
  have hAA' : AbsBound A' := by
    unfold A' StepOps.gram
    change AbsBound (fun x y => kerMul (kerT D') D' x y +
      kerMul (kerT U.avg) U.avg x y)
    rw [havg']
    exact ((hAD'.transpose.mul hAD').2).add (hAvg.transpose.mul hAvg).2
  rw [← ExpReferenceWindows.fold_cut_gram T T' hg hco hO havg hAbs,
    ← ExpReferenceWindows.fold_cut_gram T T' hg hco hU havg' hAbs']
  change ‖foldKernel T.lift T.proj A x y - foldKernel T.lift T.proj A' x y‖ ≤ K*t
  exact fold_difference_le T.lift T.proj A A' x y
    (hAA.row (T.lift x)) (hAA'.row (T.lift x)) hdiffRow

end SigmaModel.WeightLaw

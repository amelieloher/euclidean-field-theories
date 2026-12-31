module

public import SigmaModel.Proofs.Spin.Contraction.FoldedRows
public import SigmaModel.Proofs.Spin.Contraction.RowMass
public import SigmaModel.Proofs.Obs.Covariance.Prediction
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Defs.Lift.Square

/-! The one-step prediction preserves constants and has uniform folded
exponential rows (L4963–L4965 and L4983–L4986). -/

public section

open Classical

namespace SigmaModel.CostFixedPrediction

private theorem predictionOne (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i : ℕ) : predChain g C i 1 = (g i).pred (C i) := by
  simp only [predChain, Nat.add_zero, ObsFold.kerMul_one_left]

/-- The row mass and decay at the parent, in graph-distance units. -/
theorem prediction_rows (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ (a M : ℝ) (L₀ : ℕ), 0 < a ∧ 0 < M ∧
      ∀ (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
        (i : ℕ) (X : TorusChain),
      (g i).IsRegular Ag → L₀ ≤ (g i).side → IsForm F (κ i) →
      IsFreeTower g κ C → (X.per i).IsCoarse (g i) (X.per (i+1)) →
      (∀ x, ∑ y, X.liftPred g C i 1 x y = 1) ∧
      ∀ x (y : X.Grp (i + 1)), |X.liftPred g C i 1 x y| ≤
        M * Real.exp (-a * ((X.per (i + 1)).graphDist (X.liftAncestor g i 1 x) y : ℝ)) := by
  obtain ⟨r, B, L₁, hr, hB, rows⟩ :=
    SpinContraction.prediction_index_rows Prediction.proof Ag F
  obtain ⟨c, A, L₂, hc, hA, pred⟩ := Prediction.proof Ag F
  let M := 2 * B * DriftHighPrediction.latticeExpSum (r / 2) * Real.exp (4 * r)
  have hM : 0 < M := by dsimp [M]; positivity [DriftHighPrediction.latticeExpSum_pos (half_pos hr)]
  refine ⟨r / 4, M, max L₁ L₂, by positivity, hM, ?_⟩
  intro g κ C i X hg hL hform htower hcoarse
  have hpred := pred (g i) hg ((le_max_right ..).trans hL) (κ i) (C i) hform (htower.cov i)
  have hv := rows (g i) hg ((le_max_left ..).trans hL) (κ i) (C i) hform (htower.cov i)
  have hp : Summable (fun z => |κ i z|) := by
    apply summable_of_sum_le (fun z => abs_nonneg _)
    intro S
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hform.decay S)
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg F.rate_pos.le (ObsTorus.euclNorm_nonneg z)))
  have htrans := DriftHighPrediction.prediction_translate hg hp (htower.cov i)
  have he (x : X.Grp i) (y : X.Grp (i + 1)) :
      X.liftPred g C i 1 x y =
        foldKernel (X.per i).lift (X.per (i + 1)).proj ((g i).pred (C i)) x y := by
    rw [TorusChain.liftPred, predictionOne, Matrix.of_apply]
  constructor
  · intro x
    simp only [he]
    apply SpinContraction.folded_mass (X.per i) (X.per (i + 1)) _ _ hpred.2.1 x
    intro z
    have hs := ((hpred.1 [] (by simp)).1 z).1
    apply hs.of_nonneg_of_le (fun y => norm_nonneg _) (fun y => ?_)
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      unfold StepGrid.centreDist
      positivity))
  · intro x y
    rw [he]
    have hrow := (DriftHighPrediction.folded_rows hg.lawful (X.per i) (X.per (i+1))
      hcoarse htrans hr hB hv.1 hv.2).1 x y
    refine hrow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le)
    have hdist := Tools.graphDist_le_two_dist (X.per (i + 1))
      (X.liftAncestor g i 1 x) y
    have hEq : X.liftAncestor g i 1 x = (X.per i).blockOf (g i) (X.per (i + 1)) x := rfl
    rw [← hEq]
    nlinarith only [mul_le_mul_of_nonneg_left hdist hr.le]

end SigmaModel.CostFixedPrediction

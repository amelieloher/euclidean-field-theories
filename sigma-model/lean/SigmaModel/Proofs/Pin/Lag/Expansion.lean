module

public import SigmaModel.Proofs.Pin.Lag.MomentTools
public import SigmaModel.Proofs.Lift.Preliminary.Duhamel
public import SigmaModel.Proofs.Lift.PredMatrices.FoldRows
public import SigmaModel.Proofs.Obs.Trace.Rows

/-! Free prediction and short-remainder bounds for PinLagMoments, L4668–L4671. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.PinLag

/-- Absolute row bounds of the free prediction chain survive folding. -/
theorem folded_rows (Ag : ℕ → ℝ) (F : FormClass) :
    ∃ M : ℝ, ∃ L₀ : ℕ, 0 < M ∧
      ∀ (g : ℕ → StepGrid) (κ : ℕ → Lattice → ℝ)
        (C : ℕ → Lattice → Lattice → ℝ),
      (∀ j, (g j).IsRegular Ag ∧ L₀ ≤ (g j).side ∧ IsForm F (κ j)) →
      IsFreeTower g κ C →
      ∀ (X : TorusChain) i m x, ∑ y, |X.liftPred g C i m x y| ≤ M := by
  obtain ⟨c,M,L₀,hc,hM,_,h⟩ := TraceRows.proof Ag F
  refine ⟨M,L₀,hM,?_⟩
  intro g κ C hg ht X i m x
  have hr := LiftPredMatricesAux.star_abs_bound hc.le
    (h g κ C hg ht i m ((X.per i).lift x))
  have hf := Tools.fold_abs_row_bound (X.per i).lift (X.per (i+m)).proj
    (predChain g C i m) x (by simpa only [Real.norm_eq_abs] using hr)
  simpa only [tsum_fintype, Real.norm_eq_abs, TorusChain.liftPred, Matrix.of_apply] using hf.2

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {p : ℝ≥0∞} {X : TorusChain}
  {g : ℕ → StepGrid} {C : ℕ → Lattice → Lattice → ℝ}

/-- Bound a short sum of transported errors by the number of summands and the row mass. -/
theorem correction_moment (hp : 1 ≤ p) (d : ∀ j, X.Grp j → Ω → E)
    (i m : ℕ) (x : X.Grp i) {M : ℝ} {H : ℝ≥0∞}
    (hrow : ∀ j < m, ∑ y, |X.liftPred g C i j x y| ≤ M)
    (hd : ∀ j < m, ∀ y, MemLp (d (i+j) y) p μ)
    (hb : ∀ j < m, ∀ y, eLpNorm (d (i+j) y) p μ ≤ H) :
    let w := ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (d (i+j)) x
    MemLp w p μ ∧ eLpNorm w p μ ≤ m * (ENNReal.ofReal M * H) := by
  refine ⟨?_, ?_⟩
  · have he : (∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (d (i+j)) x) =
        fun q => ∑ j ∈ Finset.range m, liftKernelAct (X.liftPred g C i j) (d (i+j)) x q :=
      funext fun q => Finset.sum_apply q _ _
    rw [he]
    exact memLp_finsetSum _ fun j hj =>
      liftKernelAct_memLp (X.liftPred g C i j) _ (hd j (Finset.mem_range.mp hj)) x
  refine (eLpNorm_sum_le hp).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range m, ENNReal.ofReal M * H := by
      apply Finset.sum_le_sum
      intro j hj
      exact kernel_moment hp _ _ x (hrow j (Finset.mem_range.mp hj))
        (hb j (Finset.mem_range.mp hj))
    _ = _ := by simp

/-- A prediction of a future-dependent measurable array is future-dependent. -/
theorem prediction_future {n J l : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (i m : ℕ) (f : X.Grp (i+m) → X.LocHistory J n → E)
    (hf : ∀ y, X.IsLocFuture l (f y)) (x : X.Grp i) :
    X.IsLocFuture l (liftKernelAct (X.liftPred g C i m) f x) := by
  refine ⟨?_, ?_⟩
  · unfold liftKernelAct
    exact Finset.measurable_sum _ fun y _ => (hf y).1.const_smul _
  · intro q q' he
    unfold liftKernelAct
    exact Finset.sum_congr rfl fun y _ => by rw [(hf y).2 he]

end SigmaModel.PinLag

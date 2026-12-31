module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Cost.LiftTwo.Algebra

/-! Alternation of the uncut pin tensor, L4485–L4488 and L4517–L4522. -/

public section

namespace SigmaModel

open Bg MeasureTheory

namespace PinUncutLocal

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem gaussianG1_skew (P : Matrix I I ℝ) (m : I → ℝ)
    (F : (I → ℝ) → I → ℝ) (z : I → ℝ) (i j : I) :
    gaussianG1 P m F z i j = -gaussianG1 P m F z j i := by
  unfold gaussianG1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  rw [← mul_neg, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with ζ
  unfold wedgeCoeffs
  ring

/-- The vector inverse always returns an alternating array. -/
theorem inverse_alternating (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (F : (I → ℝ) → I → ℝ) (J : ℕ) (z : I → ℝ) :
    PinAlternating (Matrix.of (liftInverseVector P m W F J z)) := by
  intro i j
  simp only [Matrix.of_apply, liftInverseVector, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => gaussianG1_skew P m _ z i j

theorem uncut_alternating {n L : ℕ} [NeZero L] (D : LiftStepData n L) (J : ℕ)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : PinSource ((liftAux L D.strength).Grp 1) n) :
    PinAlternating (D.pinUncutTensor J q V S) := by
  classical
  unfold LiftStepData.pinUncutTensor LiftStepData.pinChartInverse
  dsimp only
  exact CostLiftTwo.tensor_alternating _ _ (inverse_alternating _ _ _ _ _ _)

end PinUncutLocal
end SigmaModel

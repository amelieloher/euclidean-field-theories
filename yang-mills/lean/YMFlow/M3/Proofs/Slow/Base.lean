module

public import YMFlow.Paper.Defs.AppBLat
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Resolvent.PK5

/-!
# l.slow, helper: the kernels at the order `t⁰` acting on fields of linear growth

`mul0 F G` is the coefficient of `t⁰` of `TKer.mul`, `app F f` the action `TKer.apply F 0`. `RB p p' F`: the rows of
`F` are summable with every polynomial weight `(1 + ‖p s - p' s'‖)^M`, uniformly in the row (sup norm on `ℝ⁴`,
the largest entry as the norm on `LieEnd N`). `Lin p f`: `‖f s‖ ≤ A(1 + ‖p s‖)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace YMFlow.M3.Proofs.Slow

open YMFlow

variable {N : ℕ} {S S' S'' : Type}

/-! ## `matAct` -/

theorem matAct_smul_right (r : ℝ) (M : LieEnd N) (v : Lie N) : matAct M (r • v) = r • matAct M v := by
  simp only [matAct, inner_smul_right, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- `matAct · v` as a continuous linear map. -/
def matActL (v : Lie N) : LieEnd N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => matAct M v
      map_add' := fun M M' => Lib.SUChart.matAct_add_left M M' v
      map_smul' := fun r M => Lib.SUChart.matAct_smul_left r M v }

/-- `matAct M ·` as a continuous linear map. -/
def matActR (M : LieEnd N) : Lie N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => matAct M v
      map_add' := fun v w => Lib.SUChart.matAct_add M v w
      map_smul' := fun r v => matAct_smul_right r M v }

theorem matAct_sub_right (M : LieEnd N) (v w : Lie N) : matAct M (v - w) = matAct M v - matAct M w :=
  (matActR M).map_sub v w

theorem matAct_tsum_left {ι : Type} {M : ι → LieEnd N} (hM : Summable M) (v : Lie N) :
    matAct (∑' i, M i) v = ∑' i, matAct (M i) v :=
  (matActL v).map_tsum hM

theorem matAct_tsum_right {ι : Type} (M : LieEnd N) {f : ι → Lie N} (hf : Summable f) :
    matAct M (∑' i, f i) = ∑' i, matAct M (f i) :=
  (matActR M).map_tsum hf

/-! ## Norms -/

theorem cN_nonneg : 0 ≤ Lib.Resolvent.cN N := by unfold Lib.Resolvent.cN; positivity

/-! ## The order-zero product and action -/

theorem apply_zero_eq (F : TKer N S S') (f : S' → Lie N) : F.apply 0 f = Lib.Resolvent.app (F 0) f := rfl

end YMFlow.M3.Proofs.Slow

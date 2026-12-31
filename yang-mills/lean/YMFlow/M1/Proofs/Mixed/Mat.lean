module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Taylor.Taylor02

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Mixed

variable {N : ℕ}

theorem logProd_eq {k : ℕ} (Y : Fin k → Lie N) (t : Fin k → ℝ) :
    _root_.YMFlow.Mixed.logProd Y t = logSU (Lib.SUChart.Psu Y t) := rfl

theorem hasFDerivAt_PM {k : ℕ} (Y : Fin k → Lie N) :
    HasFDerivAt (fun t : Fin k → ℝ => Lib.SUChart.PM Y t)
      (∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Lib.SUChart.iota N (Y i))) 0 := by
  have h := Lib.Taylor.hasFDerivAt_listProd (E := Fin k → ℝ) (A := Lib.SUChart.Mat N) (ι := Fin k)
    (fun i t => NormedSpace.exp (t (Fin.rev i) • (Lib.SUChart.iota N (Y (Fin.rev i)))))
    (fun i => (ContinuousLinearMap.proj (Fin.rev i) : (Fin k → ℝ) →L[ℝ] ℝ).smulRight
      (Lib.SUChart.iota N (Y (Fin.rev i)))) (fun i => by
      have hl := ((ContinuousLinearMap.proj (Fin.rev i) : (Fin k → ℝ) →L[ℝ] ℝ).smulRight
        (Lib.SUChart.iota N (Y (Fin.rev i)))).hasFDerivAt (x := (0 : Fin k → ℝ))
      have he := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Lib.SUChart.Mat N)
      have he' : HasFDerivAt (NormedSpace.exp : Lib.SUChart.Mat N → Lib.SUChart.Mat N) (1 : Lib.SUChart.Mat N →L[ℝ] Lib.SUChart.Mat N)
          (((ContinuousLinearMap.proj (Fin.rev i) : (Fin k → ℝ) →L[ℝ] ℝ).smulRight
            (Lib.SUChart.iota N (Y (Fin.rev i)))) 0) := by
        rw [map_zero]; exact he
      exact (he'.comp (0 : Fin k → ℝ) hl).congr_fderiv (ContinuousLinearMap.id_comp _) )
    (fun i => by simp) (List.finRange k)
  have e : (fun t : Fin k → ℝ => Lib.SUChart.PM Y t) = fun x =>
      ((List.finRange k).map fun i =>
        NormedSpace.exp (x (Fin.rev i) • (Lib.SUChart.iota N (Y (Fin.rev i))))).prod := by
    funext p; simp [Lib.SUChart.PM, List.ofFn_eq_map, Lib.SUChart.iota_apply]; rfl
  have e2 : ((List.finRange k).map fun i =>
      (ContinuousLinearMap.proj (Fin.rev i) : (Fin k → ℝ) →L[ℝ] ℝ).smulRight
        (Lib.SUChart.iota N (Y (Fin.rev i)))).sum =
      ∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Lib.SUChart.iota N (Y i)) := by
    rw [← Fin.sum_univ_def]
    exact Equiv.sum_comp Fin.revPerm
      (fun i => (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Lib.SUChart.iota N (Y i)))
  rw [e]
  exact h.congr_fderiv e2

end YMFlow.M1.Mixed

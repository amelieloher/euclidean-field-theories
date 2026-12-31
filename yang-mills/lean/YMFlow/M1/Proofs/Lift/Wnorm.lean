module

public import YMFlow.M1.Proofs.Lift.L1
public import YMFlow.M1.Statements.Kernels
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Series.Series03

/-!
# Lift: row and column sums of a form of the class (helper of Lift)

`‖K‖_0 ≤ ‖K‖_ν ≤ η⁻¹` gives real, bounded absolute row and column sums (copied from Fluctuation/Decay).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow
open scoped ENNReal NNReal

theorem ofReal_one_mul_nnnorm (x : ℝ) :
    ENNReal.ofReal (Real.exp (0 * (0 : ℝ))) * (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal |x| := by
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  exact Real.enorm_eq_ofReal_abs x

theorem row_of_class {η ν : ℝ} {K : Kern} (hη : 0 < η) (hν : 0 ≤ ν) (hK : InClass η ν K) (e : Link ℤ) :
    Summable (fun e' => |K e e'|) ∧ ∑' e', |K e e'| ≤ η⁻¹ := by
  have h := (Lib.OneStep.wnorm_mono hν).trans hK.2.2.1
  refine Lib.Series.real_of_ennreal_tsum (fun _ => abs_nonneg _) (inv_nonneg.2 hη.le) ?_
  refine le_trans ?_ h
  unfold Kern.wnorm
  refine le_trans ?_ (le_iSup _ e)
  refine le_trans ?_ (le_max_left _ _)
  refine le_of_eq (tsum_congr fun e' => ?_)
  have := ofReal_one_mul_nnnorm (K e e')
  simpa [ldist] using this.symm

theorem col_of_class {η ν : ℝ} {K : Kern} (hη : 0 < η) (hν : 0 ≤ ν) (hK : InClass η ν K) (f : Link ℤ) :
    Summable (fun e => |K e f|) ∧ ∑' e, |K e f| ≤ η⁻¹ := by
  have h := (Lib.OneStep.wnorm_mono hν).trans hK.2.2.1
  refine Lib.Series.real_of_ennreal_tsum (fun _ => abs_nonneg _) (inv_nonneg.2 hη.le) ?_
  refine le_trans ?_ h
  unfold Kern.wnorm
  refine le_trans ?_ (le_iSup _ f)
  refine le_trans ?_ (le_max_right _ _)
  refine le_of_eq (tsum_congr fun e' => ?_)
  have := ofReal_one_mul_nnnorm (K e' f)
  simpa [ldist] using this.symm

end YMFlow.M1.Lift

end

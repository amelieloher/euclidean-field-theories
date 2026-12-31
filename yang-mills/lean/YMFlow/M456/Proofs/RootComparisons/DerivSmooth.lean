module

public import YMFlow.M456.Proofs.RootComparisons.Path
public import YMFlow.Lib.SUChart.SUChart06
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.InnerProductSpace.Calculus
import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart02

/-!
# x.rootcomparisons: differentiability of products along paths

If every link of a field depends differentiably on a parameter (as matrices), so do the products along the
paths of `pathProd` and the holonomies; the links of `exp(X at e)V` do.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow
open scoped Matrix.Norms.Frobenius

variable {N : ℕ} {R : Type} [CommRing R] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem diff_inv {F : E → SU N} {x : E} (h : DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X)) x) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X)⁻¹) x := by
  simp only [Lib.Resolvent.mat_inv]
  exact h.star

theorem diff_mul {F G : E → SU N} {x : E} (hF : DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X)) x)
    (hG : DifferentiableAt ℝ (fun X => Lib.SUChart.mat (G X)) x) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X * G X)) x := by
  simp only [Lib.Resolvent.mat_mul]
  exact hF.mul hG

variable {F : E → Link R → SU N} {x : E}

theorem diff_segPos (hF : ∀ l, DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X l)) x) (p : Pt R) (i : Dir) (k : ℕ) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (segPos (F X) p i k)) x := by
  induction k with
  | zero => simp only [segPos]; exact differentiableAt_const _
  | succ k ih => simp only [segPos]; exact diff_mul ih (hF _)

theorem diff_segNeg (hF : ∀ l, DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X l)) x) (p : Pt R) (i : Dir) (k : ℕ) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (segNeg (F X) p i k)) x := by
  induction k with
  | zero => simp only [segNeg]; exact differentiableAt_const _
  | succ k ih => simp only [segNeg]; exact diff_mul ih (diff_inv (hF _))

theorem diff_segProd (hF : ∀ l, DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X l)) x) (p : Pt R) (i : Dir) (t : ℤ) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (segProd (F X) p i t)) x := by
  unfold segProd
  split_ifs
  · exact diff_segPos hF p i _
  · exact diff_segNeg hF p i _

theorem diff_pathProd (hF : ∀ l, DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X l)) x) (o : Pt R) (d : Pt ℤ) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (pathProd (F X) o d)) x := by
  unfold pathProd
  exact diff_mul (diff_mul (diff_mul (diff_segProd hF _ _ _) (diff_segProd hF _ _ _))
    (diff_segProd hF _ _ _)) (diff_segProd hF _ _ _)

theorem diff_hol (hF : ∀ l, DifferentiableAt ℝ (fun X => Lib.SUChart.mat (F X l)) x) (p : Plaq R) :
    DifferentiableAt ℝ (fun X => Lib.SUChart.mat (hol (F X) p)) x := by
  unfold hol
  exact diff_mul (diff_mul (diff_mul (hF _) (hF _)) (diff_inv (hF _))) (diff_inv (hF _))

omit [CommRing R] in
/-- The links of `exp(X at e)V` depend smoothly on `X`. -/
theorem diff_expMul_atLink [DecidableEq R] (V : Link R → SU N) (e : Link R) (l : Link R) (X : Lie N) :
    DifferentiableAt ℝ (fun Y : Lie N => Lib.SUChart.mat (expMul (atLink e Y) V l)) X := by
  simp only [expMul, Lib.Resolvent.mat_mul]
  refine DifferentiableAt.mul ?_ (differentiableAt_const _)
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y : Lie N => (atLink e Y l : Lie N)) := by
    by_cases h : l = e
    · subst h
      simp only [atLink, Pi.single_eq_same]
      exact contDiff_id
    · simp only [atLink, Pi.single_eq_of_ne h]
      exact contDiff_const
  exact ((YMFlow.Lib.SUChart.contDiff_expSU_mat hc).differentiable (by simp)) X

end YMFlow.M456.Proofs.RootComparisons

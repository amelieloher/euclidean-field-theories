module

public import SigmaModel.Defs.Grad.Weights
public import Mathlib.Analysis.Matrix.PosDef

/-! Absolute and positive trace means for finite weights, P2:L3238, L3247. -/

public section

namespace SigmaModel.GradReferenceWeights

open Grad Finset
open scoped Matrix

noncomputable section

theorem trace_mean_le {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {W C : Matrix X X ℝ} {u v : ℝ} (hv : 0 ≤ v)
    (hw : ∀ x, ∑ y, |W x y| ≤ u) (hc : ∀ x y, |C x y| ≤ v) :
    |traceMean W C| ≤ u*v := by
  classical
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [traceMean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show (u*v) * (Fintype.card X : ℝ) = ∑ _ : X, u*v by simp [mul_comm]]
  apply sum_le_sum
  intro x _
  rw [Matrix.mul_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  calc
    _ ≤ ∑ y, |W x y| * v := sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hc y x) (abs_nonneg _)
    _ = (∑ y, |W x y|) * v := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hw x) hv

theorem trace_mean_difference {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {W W₀ C C₀ : Matrix X X ℝ} {u u₀ v v₀ : ℝ} (hv : 0 ≤ v) (hv₀ : 0 ≤ v₀)
    (hw : ∀ x, ∑ y, |(W-W₀) x y| ≤ u) (hw₀ : ∀ x, ∑ y, |W₀ x y| ≤ u₀)
    (hc : ∀ x y, |C x y| ≤ v) (hc₀ : ∀ x y, |(C-C₀) x y| ≤ v₀) :
    |traceMean W C - traceMean W₀ C₀| ≤ u*v+u₀*v₀ := by
  have he : traceMean W C - traceMean W₀ C₀ =
      traceMean (W-W₀) C + traceMean W₀ (C-C₀) := by
    simp only [traceMean, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, sum_sub_distrib]
    ring
  exact (congrArg abs he).le.trans ((abs_add_le _ _).trans
    (add_le_add (trace_mean_le hv hw hc) (trace_mean_le hv₀ hw₀ hc₀)))

theorem trace_mean_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {W C : Matrix X X ℝ} (hw : W.PosSemidef) (hc : C.PosSemidef) : 0 ≤ traceMean W C := by
  let U := (hw.isHermitian.eigenvectorUnitary : Matrix X X ℝ)
  let d := hw.isHermitian.eigenvalues
  have hw' : W = U * Matrix.diagonal d * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def]
      using hw.isHermitian.spectral_theorem
  have he : (W*C).trace = (Matrix.diagonal d * (Uᴴ*C*U)).trace := by
    rw [hw', Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have hp := hc.conjTranspose_mul_mul_same U
  have hn (x : X) : 0 ≤ (Matrix.diagonal d * (Uᴴ*C*U)) x x := by
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (hw.eigenvalues_nonneg x) hp.diag_nonneg
  change 0 ≤ (W*C).trace / (Fintype.card X : ℝ)
  rw [he]
  exact div_nonneg (sum_nonneg fun x _ => hn x) (Nat.cast_nonneg _)

end
end SigmaModel.GradReferenceWeights

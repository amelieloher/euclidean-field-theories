module

public import Phi44.Defs.S7.Admissible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Entrywise Hessian differences by integration on a line (paper line 1592). -/

public section

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- A uniform envelope on the third derivative controls the Hessian along
the segment between two fields. -/
theorem shift_hessian_difference {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H)
    {r ε : ℝ} (hthird : ∀ φ xs, |derivEntry 3 H φ xs| ≤ ε * env r 1 xs)
    (q z : TorusField N) (x y : TorusSite N) :
    |hessian H q x y - hessian H (q + z) x y| ≤
      ∑ u, |z u| * (ε * env r 1 ![u, x, y]) := by
  let xs : Fin 2 → TorusSite N := ![x, y]
  let ψ (s : ℝ) := q + s • z
  let D (s : ℝ) := derivEntry 2 H (ψ s) xs
  let F (s : ℝ) := fderiv ℝ (fun d => derivEntry 2 H d xs) (ψ s)
  have hdiff := hH.differentiable_iteratedFDeriv (m := 2)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  have hd (s : ℝ) : HasDerivAt D (F s z) s := by
    have hg : DifferentiableAt ℝ (fun d => derivEntry 2 H d xs) (ψ s) :=
      hdiff.differentiableAt.continuousMultilinear_apply_const _
    have hψ : HasDerivAt ψ z s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const z).const_add q
    exact hg.hasFDerivAt.comp_hasDerivAt s hψ
  have hcoord (s : ℝ) (u : TorusSite N) :
      F s (Pi.single u 1) = derivEntry 3 H (ψ s) (Fin.cons u xs) := by
    unfold F derivEntry
    rw [hdiff.differentiableAt.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
  have hxs (u : TorusSite N) : Fin.cons u xs = ![u, x, y] := by
    funext j
    fin_cases j <;> rfl
  have hbound (s : ℝ) : ‖F s z‖ ≤ ∑ u, |z u| * (ε * env r 1 ![u, x, y]) := by
    have hexpand : F s z = ∑ u, z u * derivEntry 3 H (ψ s) (Fin.cons u xs) := by
      rw [congrArg (F s) (pi_eq_sum_univ' z)]
      simp only [map_sum, map_smul, smul_eq_mul, hcoord]
    rw [Real.norm_eq_abs, hexpand]
    calc
      _ ≤ ∑ u, |z u * derivEntry 3 H (ψ s) (Fin.cons u xs)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => by
        rw [abs_mul, hxs]
        exact mul_le_mul_of_nonneg_left (hthird (ψ s) _) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hbound s)
  rw [Real.norm_eq_abs, abs_sub_comm] at h
  simpa only [D, ψ, zero_smul, one_smul, add_zero, xs, hessian, Matrix.of_apply] using h

end Phi44.Proofs

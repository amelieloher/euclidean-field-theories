module

public import SigmaModel.Statements.Model.Series

/-!
# Absolute convergence of the edge convolution

`StepGeometrySeries` uses the exponential row bound of Paper 1, L932–L946
and L1032–L1039.

-/

public section

namespace SigmaModel

private theorem summableEdgeRow (G : StepGeometry) {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {C : ℝ} (hG : G.IsValid φ L C) (i : ℕ) (μ : Fin 2) :
    Summable (fun y : Site 0 0 => ∑ ν, |G.edge i y μ ν|) := by
  refine summable_of_sum_le (c := C) (fun y => Finset.sum_nonneg fun ν _ => abs_nonneg _) ?_
  intro s
  refine le_trans (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ν _ => ?_)
    (hG.bound i μ s)
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact Real.one_le_exp
    (mul_nonneg (div_nonneg (by norm_num) hG.pos.2.2.le) (by positivity))

theorem StepGeometrySeries.proof : StepGeometrySeries.Stmt := by
  intro V _ _ _ G φ L _ C hG i e g B hB
  have row := summableEdgeRow G hG i e.2
  have h : Summable (fun y : Site 0 0 => ∑ ν, ‖G.edge i y e.2 ν • g (e.1 + y, ν)‖) := by
    refine (row.mul_right B).of_nonneg_of_le ?_ ?_
    · exact fun y => Finset.sum_nonneg fun ν _ => norm_nonneg _
    · intro y
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro ν _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  exact ⟨h, h.of_norm_bounded fun y => norm_sum_le _ _⟩

end SigmaModel

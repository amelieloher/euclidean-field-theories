module

public import SigmaModel.Proofs.Step.Taylor.RowAction

/-! Expansion of root squares into pairs of bonds (L2068–L2074). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsFold

/-- The squared norm of an absolutely summable vector sum expands into its pair products. -/
theorem norm_tsum_sq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : ι → E) (hf : Summable fun i => ‖f i‖) :
    ‖∑' i, f i‖ ^ 2 = ∑' p : ι × ι, inner ℝ (f p.1) (f p.2) := by
  have hs : Summable (fun p : ι × ι => inner ℝ (f p.1) (f p.2)) := by
    apply Summable.of_abs
    exact (hf.mul_of_nonneg hf (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_nonneg_of_le
      (fun _ => abs_nonneg _) (fun p => abs_real_inner_le_norm _ _)
  rw [← real_inner_self_eq_norm_sq, hs.tsum_prod]
  calc
    _ = ∑' i, inner ℝ (f i) (∑' j, f j) := by
      exact ((innerSL ℝ (∑' j, f j)).map_tsum hf.of_norm).trans
        (tsum_congr fun i => real_inner_comm _ _)
    _ = _ := by
      apply tsum_congr
      intro i
      exact (innerSL ℝ (f i)).map_tsum hf.of_norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

@[expose] noncomputable def edgeDifference (v : Lattice → E) (e : EdgeOf Lattice) : E :=
  v (e.1 + unitStep e.2) - v e.1

/-- The squared root-row action equals the sum of the scalar products of two weighted bond
differences. -/
theorem root_row_square (A : EdgeOf Lattice → EdgeOf Lattice → ℝ) (ha : AbsBound A)
    (e : EdgeOf Lattice) (v : Lattice → E) {R : ℝ} (hR : ∀ x, ‖v x‖ ≤ R) :
    ‖∑' f, A e f • edgeDifference v f‖ ^ 2 =
      ∑' p : EdgeOf Lattice × EdgeOf Lattice, (A e p.1 * A e p.2) *
        inner ℝ (edgeDifference v p.1) (edgeDifference v p.2) := by
  let F := fun f => A e f • edgeDifference v f
  have hs : Summable (fun f => ‖F f‖) := ((ha.row e).mul_right (2 * R)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun f => by
      rw [show ‖F f‖ = ‖A e f‖ * ‖edgeDifference v f‖ by rw [norm_smul]]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [hR (f.1 + unitStep f.2), hR f.1]))
  rw [norm_tsum_sq F hs]
  apply tsum_congr
  intro p
  simp only [F, real_inner_smul_left, real_inner_smul_right]
  ring

end SigmaModel.ModelTaylorAux


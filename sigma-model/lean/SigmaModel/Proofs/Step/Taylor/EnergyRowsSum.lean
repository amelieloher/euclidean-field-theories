module

public import SigmaModel.Proofs.Step.Taylor.QuadraticRows

/-! The output energy in terms of the pair of bond differences (L2068–L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ObsFold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Adding the two kinds of energy rows gives the local gradient square and the root square. -/
theorem energy_rows_pair (A : EdgeOf Lattice → EdgeOf Lattice → ℝ) (ha : AbsBound A)
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (S : Finset (EdgeOf Lattice)) (w : EdgeOf Lattice → ℝ)
    (v : Lattice → E) {R : ℝ} (hR : ∀ x, ‖v x‖ ≤ R) :
    (1 / 2 : ℝ) * ∑ r ∈ Finset.univ ×ˢ S,
      w r.2 * ‖∑' x, rowKer unitStep c₀ A r x • v x‖ ^ 2 =
    ∑ e ∈ S, w e / 2 * (c₀ * ‖edgeDifference v e‖ ^ 2 +
      ∑' p : EdgeOf Lattice × EdgeOf Lattice, (A e p.1 * A e p.2) *
        inner ℝ (edgeDifference v p.1) (edgeDifference v p.2)) := by
  rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fin.sum_univ_two, row_action A ha c₀ _ v hR, Fin.isValue,
    ite_true, ite_false, one_ne_zero, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c₀), mul_pow, Real.sq_sqrt hc₀,
    edgeDifference]
  rw [show c₀ * ‖v (e.1 + unitStep e.2) - v e.1‖ ^ 2 =
    c₀ * ‖edgeDifference v e‖ ^ 2 by rfl]
  rw [show (∑' f, A e f • (v (f.1 + unitStep f.2) - v f.1)) =
    ∑' f, A e f • edgeDifference v f by rfl, root_row_square A ha e v hR]
  simp only [edgeDifference]
  ring

end SigmaModel.ModelTaylorAux

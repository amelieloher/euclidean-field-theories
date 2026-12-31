module

public import SigmaModel.Proofs.Drift.FoldedJets.FiniteInput
public import SigmaModel.Proofs.Drift.FoldedJets.FiniteRealization
import SigmaModel.Proofs.Step.Exact.Exact

/-!
# Exact matrix identities for the finite conditional comparison, L2219–2229.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux
open scoped Matrix

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]

/-- The finite precision, prediction and energy identities used in the
integral comparison. -/
structure ExactInputData (I : SigmaModel.FormalInput X Y) (κ : Lattice → ℝ) : Prop where
  mass : LowExpansionAux.FormalInput.FieldMass I
  covariance : (Matrix.of I.ops.cov).PosDef
  precision : Matrix.of I.prec = (Matrix.of I.ops.cov)⁻¹
  kinetic : (Matrix.of I.rows)ᵀ * Matrix.of I.rows =
    foldKernel I.fine.lift I.fine.proj (convKer κ)
  prediction : Matrix.of I.ops.pred = Matrix.of I.ops.cov * (Matrix.of I.ops.avg)ᵀ
  coarse : (Matrix.of I.rows')ᵀ * Matrix.of I.rows' =
    1 - Matrix.of I.ops.avg * Matrix.of I.ops.cov * (Matrix.of I.ops.avg)ᵀ

omit [DecidableEq X] [DecidableEq Y] in
theorem full_gram (I : SigmaModel.FormalInput X Y) :
    (Matrix.of I.full)ᵀ * Matrix.of I.full = Matrix.of I.prec := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [SigmaModel.FormalInput.full, Matrix.transpose_apply, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul_neg]
  unfold SigmaModel.FormalInput.prec StepOps.gram
  simp [kerMul, kerT, SigmaModel.FormalInput.rows, tsum_fintype]

omit [DecidableEq X] [DecidableEq Y] in
theorem precision_split (I : SigmaModel.FormalInput X Y) :
    Matrix.of I.prec = (Matrix.of I.rows)ᵀ * Matrix.of I.rows +
      (Matrix.of I.ops.avg)ᵀ * Matrix.of I.ops.avg := by
  rw [← full_gram I]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  simp only [SigmaModel.FormalInput.full, Matrix.transpose_apply, Matrix.of_apply,
    Sum.elim_inl,Sum.elim_inr,neg_mul_neg]

theorem exact_input_data {Cl : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted Cl g sym κ C ε ε')
    (P : Periods X) (U : Periods Y) (hPU : P.IsCoarse g U) (n : ℕ) (a : PolyCoef) :
    ExactInputData (formalInput n Cl.c₀ sym g O a P U) κ := by
  let I := formalInput n Cl.c₀ sym g O a P U
  let K : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
  let Q := driftAverageMatrix g P U
  let H := K + Qᵀ * Q
  have hQ : Matrix.of I.ops.avg = Q := folded_avg_eq h P U
  obtain ⟨hK,hH,hC,hP,hS⟩ := folded_matrix_data h P U hPU
  change (Matrix.of I.rows)ᵀ * Matrix.of I.rows = K at hK
  change H.PosDef at hH
  change Matrix.of I.ops.cov = H⁻¹ at hC
  change Matrix.of I.ops.pred = H⁻¹ * Qᵀ at hP
  change (Matrix.of I.rows')ᵀ * Matrix.of I.rows' = 1 - Q * H⁻¹ * Qᵀ at hS
  have hp : Matrix.of I.prec = H := by
    rw [← full_gram]
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [SigmaModel.FormalInput.full, Matrix.transpose_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, neg_mul_neg]
    have hk := congrFun (congrFun hK x) y
    rw [Matrix.mul_apply] at hk
    simp only [Matrix.transpose_apply, Matrix.of_apply] at hk
    rw [hk]
    have hq : (∑ r, I.ops.avg r x * I.ops.avg r y) = (Qᵀ * Q) x y := by
      rw [← hQ, Matrix.mul_apply]
      rfl
    rw [hq]
    rfl
  refine ⟨finite_mass I (FormalExact.proof Cl g O sym κ C ε ε' h n a X Y P U hPU).1,
    (by rw [hC]; exact hH.inv), ?_,hK,?_,?_⟩
  · rw [hp,hC, Matrix.nonsing_inv_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
  · rw [hP,hC,hQ]
  · rw [hS,hC,hQ]

end SigmaModel.DriftFoldedJets

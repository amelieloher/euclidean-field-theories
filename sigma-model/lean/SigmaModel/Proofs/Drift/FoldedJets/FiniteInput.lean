module

public import SigmaModel.Proofs.Step.Exact.Adapted
public import SigmaModel.Proofs.Spin.Rough.Gram
public import SigmaModel.Proofs.Drift.PlaneMap.Grid
public import Mathlib.Analysis.Matrix.Order

/-!
# Folded Step matrices in the common chart, L2219–2224 and L2250–2251.
The regular step identifies the precision, covariance, prediction and
output quadratic form on any compatible finite quotient.
-/

public section

namespace SigmaModel.DriftFoldedJets

open scoped Matrix
open ObsFold ObsTorus PeriodQuotient

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The folded observation agrees with the finite matrix in the chart formula. -/
theorem folded_avg_eq {Cl : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted Cl g sym κ C ε ε')
    (P : Periods X) (U : Periods Y) :
    Matrix.of (O.fold P U).avg = driftAverageMatrix g P U := by
  rw [DriftPlaneMap.average_matrix_eq_fold g h.regular.grid.lawful]
  ext y x
  change foldKernel U.lift P.proj O.avg y x = _
  rw [h.regular.step.2.2.1]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem folded_rows_gram {Cl : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted Cl g sym κ C ε ε')
    (P : Periods X) (U : Periods Y) :
    let D := rowKer P.step Cl.c₀ (O.fold P U).root
    kerMul (kerT D) D = foldKernel P.lift P.proj (convKer κ) := by
  intro D
  have hroot := SpinRough.folded_root_gram P h.regular.root h.valid.c_pos.le
    (by linarith [h.valid.d_pos, h.valid.d_lt])
  change kerMul (kerT D) D = _
  have hd : D = rowKer P.step Cl.c₀ ((coarseSites P).edges.fold
      (coarseSites P).edges (edgeKer ε)) := by
    unfold D StepOps.fold
    rw [h.regular.step.2.2.2.1]
    rfl
  rw [hd]
  exact hroot

/-- The regular step gives the positive finite precision and both Schur matrices. -/
theorem folded_matrix_data {Cl : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted Cl g sym κ C ε ε')
    (P : Periods X) (U : Periods Y) (hPU : P.IsCoarse g U) :
    let V := O.fold P U
    let K : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
    let Q := driftAverageMatrix g P U
    let H := K + Qᵀ * Q
    let D : Matrix (RowOf X) X ℝ := rowKer P.step Cl.c₀ V.root
    let D' : Matrix (RowOf Y) Y ℝ := rowKer U.step Cl.c₀ V.root'
    Dᵀ * D = K ∧ H.PosDef ∧ Matrix.of V.cov = H⁻¹ ∧
      Matrix.of V.pred = H⁻¹ * Qᵀ ∧ D'ᵀ * D' = 1 - Q * H⁻¹ * Qᵀ := by
  intro V K Q H D D'
  obtain ⟨hex, _⟩ := ExactKernel.exact_folded_small h P U hPU
  have hQ : Matrix.of V.avg = Q := folded_avg_eq h P U
  have hK : Dᵀ * D = K := by
    have he := folded_rows_gram h P U
    ext x y
    have hv := congrFun (congrFun he x) y
    rw [Matrix.mul_apply]
    change (∑ r, D r x * D r y) = K x y
    simpa only [kerMul, kerT, tsum_fintype] using hv
  have hgram : Matrix.of (V.gram P.step Cl.c₀) = Dᵀ * D + Qᵀ * Q := by
    rw [← hQ]
    ext x y
    change V.gram P.step Cl.c₀ x y = (Dᵀ * D) x y +
      ((Matrix.of V.avg)ᵀ * Matrix.of V.avg) x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [StepOps.gram, kerMul, kerT, tsum_fintype, Matrix.transpose_apply,
      Matrix.of_apply]
    rfl
  rw [hK] at hgram
  have hleft : Matrix.of V.cov * H = 1 := by
    change Matrix.of V.cov * (K + Qᵀ * Q) = 1
    rw [← hgram]
    ext x y
    have he := congrFun (congrFun hex.cov_left x) y
    by_cases hxy : x = y <;>
      simpa [kerMul, kerOne, tsum_fintype, Matrix.mul_apply, Matrix.one_apply, V, hxy] using he
  have hunit : IsUnit H := by
    have hd := congrArg Matrix.det hleft
    rw [Matrix.det_mul, Matrix.det_one] at hd
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_of_mul_isUnit_right (hd ▸ isUnit_one)
  have hps : H.PosSemidef := by
    change (K + Qᵀ * Q).PosSemidef
    rw [← hK]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.posSemidef_conjTranspose_mul_self D).add
        (Matrix.posSemidef_conjTranspose_mul_self Q))
  have hC : Matrix.of V.cov = H⁻¹ := (Matrix.inv_eq_left_inv hleft).symm
  have hp : Matrix.of V.pred = H⁻¹ * Qᵀ := by
    rw [← hC, ← hQ, hex.pred_eq]
    ext x y
    simp [kerMul, kerT, tsum_fintype, Matrix.mul_apply, V]
  refine ⟨hK, hps.posDef_iff_isUnit.mpr hunit, hC, hp, ?_⟩
  rw [Matrix.mul_assoc Q H⁻¹, ← hp, ← hQ]
  ext x y
  have he := hex.next_eq x y
  rw [Matrix.mul_apply]
  change (∑ r, D' r x * D' r y) = _
  by_cases hxy : x = y <;>
    simpa [D', V, kerMul, kerT, kerOne, tsum_fintype, Matrix.mul_apply,
      Matrix.one_apply, hxy] using he

end

end SigmaModel.DriftFoldedJets

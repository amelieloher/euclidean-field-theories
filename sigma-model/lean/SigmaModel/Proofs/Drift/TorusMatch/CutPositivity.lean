module

public import SigmaModel.Proofs.Drift.TorusMatch.CovariancePositive
public import SigmaModel.Proofs.Drift.TorusMatch.FoldInvariant
import SigmaModel.Proofs.Step.FormalBounds.KernelBounds
import SigmaModel.Proofs.Step.Symmetry.Edges
import all SigmaModel.Proofs.Spin.Output.Precision
import all SigmaModel.Proofs.Drift.TorusMatch.Truncation
import SigmaModel.Proofs.Step.FormalBounds.ConnectedMonomials

/-!
# Positive covariance of the short-range finite input, L2219–L2238
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical ObsTorus ObsTorus.PeriodQuotient ObsFold FormalBoundsEstimates
open scoped Matrix

/-- A finite covariance cutoff remains positive semidefinite whenever
its exponential entry error is smaller than the inverse precision's
explicit quadratic gap. -/
theorem cut_covariance_psd {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε')
    (T : Periods X) (U : Periods Y) (hTU : T.IsCoarse g U)
    {c B R : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hSmall : O.SmallOn g Periods.plane Periods.plane c B)
    (herror : Real.exp (-(c/2)*R)*B*Fintype.card X ≤
      (((√𝒞.c₀+B)*(4*Real.exp c)*((√𝒞.c₀+B)*(2*Real.exp c)) + B*B) *
        (1+Fintype.card X : ℝ))⁻¹) :
    (Matrix.of ((cutOps g Periods.plane Periods.plane O R).fold T U).cov).PosSemidef := by
  let J : FormalInput X Y := formalInput 0 𝒞.c₀ sym g O 0 T U
  let A : Matrix X X ℝ := Matrix.of ((cutOps g Periods.plane Periods.plane O R).fold T U).cov
  let H : Matrix X X ℝ := J.prec
  let P := fineSites T U h.regular.grid.lawful hTU
  have hInv := regular_foldInvariant h.valid h.regular T U hTU
  have hfold := fold_smallOn h.regular.grid.lawful T U hTU hInv hc.le hSmall
  have hExact := StepSymmetry.adapted_fold_exact h T U hTU
  have hinv := SpinOutput.cov_gram_inverse hExact
  have hH₀ : H.PosSemidef := by
    rw [show H = _ from SpinOutput.gram_decomposition (O.fold T U) T.step 𝒞.c₀]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).add
      (Matrix.posSemidef_conjTranspose_mul_self _)
  have hH : H.PosDef := hH₀.posDef_iff_isUnit.mpr (IsUnit.of_mul_eq_one_right _ hinv)
  have hInvEq : H⁻¹ = J.ops.cov := Matrix.inv_eq_left_inv hinv
  have hsym : A.IsHermitian := by
    have hCut := cutOps_invariant h.regular.grid.lawful T U hTU hInv R
    let K := (cutOps g Periods.plane Periods.plane O R).cov
    have hs : kerT K = K := by
      funext x y
      change (if Periods.plane.dist y x ≤ R then O.cov y x else 0) =
        (if Periods.plane.dist x y ≤ R then O.cov x y else 0)
      rw [ObsEnergy.dist_symm Periods.plane y x, h.regular.exact.cov_symm]
    have hT := P.fold_transpose P hCut.cov
    rw [hs] at hT
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hT.symm
  have hprec := prec_kernel_bound J hc.le hB.le hfold
  have hentry := covariance_uniform_bound T hc.le hprec
  have hdiff := (folded_cut_tail h.regular.grid.lawful T U hTU hInv hc.le hSmall R).cov
  have hδ := covariance_uniform_bound T (by linarith : 0 ≤ c/2) hdiff
  apply covariance_perturbation_posSemidef H hH A hsym
    (by positivity) (by positivity) hentry ?_ herror
  intro x y
  rw [hInvEq, abs_sub_comm]
  exact hδ x y

end SigmaModel.DriftTorusMatch

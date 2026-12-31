module

public import Phi44.Proofs.S12.Transfers.VectorEnergy
public import Phi44.Statements.S12.ChainRule
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Phi44.Proofs.S1314.TwoGrad.BlockContraction
import Phi44.Proofs.S1314.TwoGrad.ForwardCov

/-!
# Covariance and block contractions

The covariance of the accumulated forward noise and the adjoint
normalized block sum have uniform Euclidean operator bounds, as used
in paper lines 4054–4064.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44.Proofs.Transfers

private theorem covariance_unique {I : Type*} [Fintype I] [DecidableEq I]
    {S R : Matrix I I ℝ} (hS : S.PosSemidef) (hR : R.PosSemidef)
    (h : (multivariateGaussian 0 S).map WithLp.ofLp = (multivariateGaussian 0 R).map WithLp.ofLp) :
    S = R := by
  have he := congrArg (Measure.map (WithLp.toLp 2)) h
  rw [Measure.map_map (WithLp.measurable_toLp _ _) (WithLp.measurable_ofLp _ _),
    Measure.map_map (WithLp.measurable_toLp _ _) (WithLp.measurable_ofLp _ _)] at he
  change (multivariateGaussian 0 S).map id = (multivariateGaussian 0 R).map id at he
  rw [Measure.map_id, Measure.map_id] at he
  ext i j
  rw [← covariance_eval_multivariateGaussian hS, he, covariance_eval_multivariateGaussian hR]

/-- The covariance asserted by (e.liftlaw) has the standard uniform bound. -/
public theorem liftCov_bound (Ch : ObservationChain) (hb : Odd Ch.b) (hb₂ : 2 ≤ Ch.b)
    (e d : ℕ) (h : e + d ≤ Ch.M + 1)
    {S : Matrix (TorusSite (Ch.extSide (e + d))) (TorusSite (Ch.extSide (e + d))) ℝ}
    (hS : S.PosSemidef)
    (hLaw : ∀ φ, Ch.forwardLaw e d h φ = (multivariateGaussian 0 S).map
      (fun ξ => Ch.meanMap e d h *ᵥ φ + WithLp.ofLp ξ)) :
    ∀ v, v ⬝ᵥ (S *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
  obtain ⟨R, hR, hRle, hRLaw⟩ := TwoGrad.forwardLaw_cov_le Ch hb hb₂ e d h
  have heq : S = R := covariance_unique hS hR (by
    simpa only [mulVec_zero, zero_add] using (hLaw 0).symm.trans (hRLaw 0))
  rw [heq]
  exact hRle

private theorem cast_row_norm {X : Type*} [Fintype X] [DecidableEq X]
    {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N')
    (A : Matrix (TorusSite N') X ℝ) : ‖A.submatrix (castSite h) id‖ = ‖A‖ := by
  subst N'
  rfl

/-- The block sum is a contraction at positive lag, including the spin link. -/
public theorem blockSum_norm (Ch : ObservationChain) (hb : Odd Ch.b) (hSide : ∀ j, 1 < Ch.side j)
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1) :
    ‖Ch.blockSum e (d + 1) h‖ ≤ 1 := by
  cases e with
  | succ e => exact TwoGrad.real_matrix_norm_le_one _ (TwoGrad.blockSum_gram_eq Ch hb e (d + 1) h).le
  | zero =>
    let p := Ch.extSide_spins d
    let B := Ch.blockSum 0 (d + 1) h
    let A := Ch.spinBlockSum d (by omega)
    have hB : B = A.submatrix (castSite p) id := by
      have hc {N N' : ℕ} (p : N = N') (x : TorusSite N) : castSite p.symm (castSite p x) = x := by
        subst N'
        rfl
      ext x y
      change B x y = B (castSite p.symm (castSite p x)) y
      rw [hc]
    calc
      ‖B‖ = ‖A‖ := (congrArg norm hB).trans (cast_row_norm p A)
      _ ≤ 1 := TwoGrad.real_matrix_norm_le_one A (TwoGrad.spinBlockSum_gram_le Ch hb d (by omega) (hSide d))

/-- The adjoint block sum contracts complex Euclidean energy. -/
public theorem blockSum_adjoint_energy (Ch : ObservationChain) (hb : Odd Ch.b) (hSide : ∀ j, 1 < Ch.side j)
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (v : TorusSite (Ch.extSide (e + (d + 1))) → ℂ) :
    energy (act (Ch.blockSum e (d + 1) h)ᵀ v) ≤ energy v := by
  have hB := blockSum_norm Ch hb hSide e d h
  have hBt : ‖(Ch.blockSum e (d + 1) h)ᵀ‖ ≤ 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose] using hB
  simpa only [energy, act, one_pow, one_mul] using TwoGrad.matrix_complex_sq_le _ v hBt

end Phi44.Proofs.Transfers

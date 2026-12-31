module

public import SigmaModel.Proofs.Exp.WeightFactor.MatrixReadout
public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets
import SigmaModel.Proofs.Bg.Gauss.Charts.MatrixBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth matrix readouts and finite entry jet bounds (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open scoped Matrix Matrix.Norms.Operator Topology
open Bg.ChartEstimates LiftFlatScore

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq ι] in
theorem matrix_smooth {r : ℕ} {f : E → Matrix ι ι ℝ} {x : E}
    (hf : ∀ i j, ContDiffAt ℝ r (fun z => f z i j) x) : ContDiffAt ℝ r f x := by
  let e : (ι → ι → ℝ) ≃L[ℝ] Matrix ι ι ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have h : ContDiffAt ℝ r (fun (z : E) (i j : ι) => f z i j) x :=
    contDiffAt_pi.2 fun i => contDiffAt_pi.2 (hf i)
  exact e.contDiff.contDiffAt.comp x h

/-- Entrywise pointwise jet estimates imply the operator norm estimate with one finite factor. -/
theorem matrix_jet {r : ℕ} {f : E → Matrix ι ι ℝ} {x : E} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i j, JetAt r (fun z => f z i j) x B) :
    JetAt r f x ((Fintype.card ι : ℝ)*B) := by
  have hs := matrix_smooth (fun i j => (hf i j).smooth)
  refine ⟨hs, fun k hk => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  refine (normMatrixOfEntryBound (K := B * ∏ l, ‖v l‖) (by positivity)
    fun i j => ?_).trans_eq (by ring)
  let L := matrixEntry i j
  have hL := L.iteratedFDeriv_comp_left hs (i := k) (by exact_mod_cast hk)
  have hLv := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ => M v) hL
  change iteratedFDeriv ℝ k (fun z => f z i j) x v = (iteratedFDeriv ℝ k f x v) i j at hLv
  rw [← hLv]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hf i j).norm_le k hk) (by positivity))

/-- The nonsingular inverse of one plus a contraction is smooth on its contraction domain. -/
theorem smooth_inverse_one_add (Q : Matrix ι ι ℝ) (hQ : ‖Q‖ < 1) (r : ℕ) :
    ContDiffAt ℝ r (fun Z : Matrix ι ι ℝ => (1+Z)⁻¹) Q := by
  have hR : ContDiffAt ℝ r (fun Z : Matrix ι ι ℝ => Ring.inverse (1+Z)) Q := by
    have hu : IsUnit (1+Q) := by simpa only [sub_neg_eq_add] using
      isUnit_one_sub_of_norm_lt_one (show ‖-Q‖ < 1 by simpa using hQ)
    have h := analyticAt_inverse (𝕜 := ℝ) hu.unit
    rw [hu.unit_spec] at h
    exact h.contDiffAt.comp Q (contDiffAt_const.add contDiffAt_id)
  apply hR.congr_of_eventuallyEq
  have he : ∀ᶠ Z in nhds Q, ‖Z‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hQ
  filter_upwards [he] with Z hZ
  have hu : IsUnit (1+Z) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one
      (show ‖-Z‖ < 1 by simpa using hZ)
  exact Matrix.inv_eq_right_inv (Ring.mul_inverse_cancel _ hu)

/-- The matrix logarithm on the open unit ball is smooth. -/
theorem smooth_log_one_add (Q : Matrix ι ι ℝ) (hQ : ‖Q‖ < 1) (r : ℕ) :
    ContDiffAt ℝ r (fun Z : Matrix ι ι ℝ => NormedSpace.log (1+Z)) Q :=
  (analyticAt_log_one_add Q hQ).contDiffAt

end SigmaModel.WeightFactor

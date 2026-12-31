module

public import SigmaModel.Proofs.Drift.FoldedJets.CoarseTime
public import SigmaModel.Proofs.Drift.FoldedJets.NumeratorCoefficients
public import SigmaModel.Proofs.Drift.FiniteConditional.Matrix
public import SigmaModel.Proofs.Drift.FiniteJoint.Area
import all SigmaModel.Proofs.Drift.FiniteJoint.JointPhase

/-!
# The two common-chart action coefficients, L2255–2263.
-/

public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite DriftFiniteJoint DriftFiniteConditionalAux
open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ} (I : SigmaModel.FormalInput X Y)
    (v : Y → Amb d) {κ : Lattice → ℝ}

private theorem lift_tail_of_tangent (w : Amb (d+1))
    (h : inner ℝ (pole d) w = 0) : liftTail (readTail w) = w := by
  rw [← tang_pole_tail]
  simp [tang,h]

private theorem lift_tail_norm_sq (w : Amb d) : ‖liftTail w‖^2 = ‖w‖^2 := by
  rw [← real_inner_self_eq_norm_sq, lift_tail_inner, real_inner_self_eq_norm_sq]

theorem common_affine_cost (D : ExactInputData I κ)
    (w : X → Amb (d+1)) (htan : ∀ x, inner ℝ (pole d) (w x) = 0) :
    affineNorm (Matrix.of I.full) (commonOffset (X := X) v) w / 2 =
      driftFiniteQuadratic (foldKernel I.fine.lift I.fine.proj (convKer κ))
        (fun x => readTail (w x)) +
      (∑ y, ‖v y - ∑ x, I.ops.avg y x • readTail (w x)‖^2)/2 := by
  unfold affineNorm affineField
  rw [Fintype.sum_sum_type,add_div]
  simp only [SigmaModel.FormalInput.full, commonOffset, Sum.elim_inl,Sum.elim_inr,
    Matrix.of_apply, add_zero, neg_smul]
  have hk := row_norm_quad (Matrix.of I.rows) w
  rw [D.kinetic] at hk
  have he (x y : X) : inner ℝ (w x) (w y) =
      inner ℝ (readTail (w x)) (readTail (w y)) := by
    conv_lhs =>
      rw [← lift_tail_of_tangent (w x) (htan x), ← lift_tail_of_tangent (w y) (htan y),
        lift_tail_inner]
  simp only [fieldApply,Matrix.of_apply,he,DriftTorus.kineticGram] at hk
  rw [hk]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  have hh : (liftTail (v y) - ∑ x, I.ops.avg y x • w x) =
      liftTail (v y - ∑ x, I.ops.avg y x • readTail (w x)) := by
    ext i
    cases i using Fin.cases with
    | zero =>
      have hz (x : X) : w x 0 = 0 := by rw [← pole_inner]; exact htan x
      simp [liftTail,hz]
    | succ i => simp [liftTail,readTail]
  rw [Finset.sum_neg_distrib,neg_add_eq_sub,hh,lift_tail_norm_sq]

theorem coarse_origin (D : ExactInputData I κ) :
    coarseTime I v 0 = driftFiniteQuadratic
      (1-Matrix.of I.ops.avg * Matrix.of I.ops.cov * (Matrix.of I.ops.avg)ᵀ) v := by
  unfold coarseTime
  simp only [zero_mul,add_zero]
  have h := row_norm_quad (Matrix.of I.rows') v
  rw [D.coarse] at h
  simpa only [fieldApply,Matrix.of_apply,DriftTorus.kineticGram,driftFiniteQuadratic] using h

theorem common_affine_mean (D : ExactInputData I κ) :
    affineNorm (Matrix.of I.full) (commonOffset (X := X) v) (commonMean I v)/2 =
      coarseTime I v 0 := by
  let K : Matrix X X ℝ := foldKernel I.fine.lift I.fine.proj (convKer κ)
  let Q := Matrix.of I.ops.avg
  let C := Matrix.of I.ops.cov
  have hH : K + Qᵀ*Q = C⁻¹ := by
    unfold K Q C
    rw [← D.kinetic, ← precision_split I, D.precision]
  have hC : (K+Qᵀ*Q)⁻¹ = C := by
    rw [hH,Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr D.covariance.det_pos.ne')]
  have htan (x : X) : inner ℝ (pole d) (commonMean I v x) = 0 :=
    ((TangentGaussian.proof X (RowOf X ⊕ Y) (d+1) commonRef
      (Matrix.of I.full) C D.covariance).2.2.2 (commonOffset (X := X) v) 0).1 x
  rw [common_affine_cost I v D _ htan, coarse_origin I v D]
  have he : (fun x => readTail (commonMean I v x)) = prediction (C*Qᵀ) v :=
    funext (common_mean_read I v)
  simp_rw [show ∀ x, readTail (commonMean I v x) = prediction (C*Qᵀ) v x from
    fun x => congrFun he x]
  have h := complete_square_field K Q (prediction (C*Qᵀ) v) v
    (hH.symm ▸ D.covariance.inv)
  dsimp only at h
  rw [hC,sub_self] at h
  simpa only [K,Q,C,Matrix.of_apply,driftFiniteQuadratic,Matrix.mul_assoc,
    Pi.zero_apply,inner_zero_left,mul_zero,Finset.sum_const_zero,zero_div,zero_add] using h

omit [DecidableEq X] [DecidableEq Y] in
theorem common_phase_time (w : X → Amb (d+1))
    (htan : ∀ x, inner ℝ (pole d) (w x) = 0) (g : ℝ) :
    commonPhase I v κ g w =
      let u := fun x => readTail (w x)
      coarseTime I v (g^2) - scaledEnergy I.fine κ I.poly u 1 (g^2) -
        scaledObservation (Matrix.of I.ops.avg) u v (g^2) + scaledArea u (g^2) +
        (affineNorm (Matrix.of I.full) (commonOffset (X := X) v) w -
          affineNorm (Matrix.of I.full) (commonOffset (X := X) v) (commonMean I v))/2 := by
  unfold commonPhase commonCost scaledArea
  rw [coarse_time_eq]
  have he (x : X) : ‖w x‖^2 = ‖readTail (w x)‖^2 := by
    calc
      _ = ‖liftTail (readTail (w x))‖^2 := by rw [lift_tail_of_tangent _ (htan x)]
      _ = _ := lift_tail_norm_sq _
  simp_rw [he]
  ring

end

end SigmaModel.DriftFoldedJets

module

public import SigmaModel.Proofs.Drift.FiniteConditional.Local
public import SigmaModel.Proofs.Drift.OneStep.FoldTimePath

/-!
# Scalar time coefficients for DriftFiniteScalarWick, L2257–2263.
Use the fixed reference Gaussian and the conditional identity, with the
determinant coefficient subtracted.
-/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.DriftScalarWick
open DriftFiniteConditionalAux DriftMapOneStepBounds

noncomputable section

theorem finite_joint_coefficients {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (K : Fin 3 → X → X → ℝ) (F : Fin 2 → DriftTensor d X 4)
    (G : DriftTensor d X 6) (u : X → Amb d) :
    let V := finiteJetEval K F G
    let W j := driftFiniteCoeff j (fun t => driftFiniteJointAction Q (V t) t u 0)
    W 1 = driftFiniteQuadratic (Matrix.of (K 1)) u + (driftActionTerms Q (V 0) u 0).1 ∧
    W 2 = driftFiniteQuadratic (Matrix.of (K 2)) u + (F 1).diag u / 24 +
      (driftActionTerms Q (V 0) u 0).2 := by
  intro V W
  let q j := driftFiniteQuadratic (Matrix.of (K j)) u
  let r := (driftActionTerms Q (V 0) u 0).1
  let b := (driftActionTerms Q (V 0) u 0).2
  let k := (∑ y, ‖(0 : Y → Amb d) y - ∑ x, Q y x • u x‖ ^ 2) / 2
  have hK (t : ℝ) : driftFiniteQuadratic (Matrix.of (V t).K) u =
      q 0 + t*q 1 + t^2*q 2 := by
    unfold q driftFiniteQuadratic V finiteJetEval
    simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hF (t : ℝ) : (V t).F.diag u = (F 0).diag u + t*(F 1).diag u := by
    unfold V finiteJetEval DriftTensor.diag
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpoly (t : ℝ) : driftFiniteJointAction Q (V t) t u 0 =
      (q 0 + k) + t*(q 1+r) + t^2*(q 2+(F 1).diag u/24+b) := by
    unfold driftFiniteJointAction driftFiniteEnergyAction driftFiniteAreaAction
    rw [hK, hF]
    simp only [r, b, driftActionTerms, hF, zero_mul, add_zero]
    simp only [V, finiteJetEval, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), Finset.sum_const_zero, mul_zero, zero_div, sub_zero]
    simp only [k, Pi.zero_apply]
    ring
  have hfun : (fun t => driftFiniteJointAction Q (V t) t u 0) =
      fun t => (q 0 + k) + t*(q 1+r) + t^2*(q 2+(F 1).diag u/24+b) := funext hpoly
  have h := coeff_action (q := fun _ => q 0 + k) (a := fun _ => q 1+r)
    (b := fun _ => q 2+(F 1).diag u/24+b) contDiffAt_const contDiffAt_const contDiffAt_const
  simpa only [W, hfun, coeff_const _ (by decide : (1 : ℕ) ≠ 0),
    coeff_const _ (by decide : (2 : ℕ) ≠ 0), zero_add] using h

theorem conditional_scalar_coefficients {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (D : Data d X Y) :
    let f := fun t => driftFiniteEffectiveAction D.Q (D.T t) t 0
    let W j z := driftFiniteCoeff j (fun t => driftFiniteJointAction D.Q (D.T t) t (field z) 0)
    let μ := D.ν 0
    driftFiniteCoeff 1 f = (∫ z, W 1 z ∂μ) - driftFiniteCoeff 1 D.f ∧
    driftFiniteCoeff 2 f = (∫ z, W 2 z ∂μ) -
      ((∫ z, W 1 z ^ 2 ∂μ) - (∫ z, W 1 z ∂μ)^2)/2 - driftFiniteCoeff 2 D.f := by
  intro f W μ
  have hu (z : X × Fin d → ℝ) : D.u 0 0 z = field z := by
    unfold Data.u
    have hp : prediction (D.P 0) (0 : Y → Amb d) = 0 := by
      funext x
      simp [prediction]
    rw [hp, zero_add]
  have he : D.e 0 = fun t => D.f t + f t := by
    funext t
    simp only [Data.e, driftFiniteAreaAction, driftFiniteQuadratic, Pi.zero_apply,
      norm_zero, inner_zero_left, mul_zero, Finset.sum_const_zero, zero_div, add_zero]
    simp only [f, driftFiniteEffectiveAction, driftFiniteQuadratic, Pi.zero_apply, inner_zero_left,
      mul_zero, Finset.sum_const_zero, zero_div, zero_add, Data.a, Data.b, Data.C, Data.H, Data.K]
    ring
    simp
  have h := D.conditional_at 0
  simp only [hu] at h
  rw [he] at h
  have hf := D.smoothEffective (0 : Y → Amb d)
  change ContDiffAt ℝ 2 f 0 at hf
  rw [coeff_add (j := 1) (D.smoothf.of_le (by norm_num)) (hf.of_le (by norm_num)),
    coeff_add D.smoothf hf] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end
end SigmaModel.DriftScalarWick

module

public import SigmaModel.Proofs.Drift.FoldedJets.FoldedCommon
public import SigmaModel.Proofs.Drift.FoldedJets.PhaseJetBounds
public import SigmaModel.Proofs.Drift.FoldedJets.ComparisonRepresentation
import all SigmaModel.Proofs.Drift.FiniteConditional.Proof
import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
import Mathlib.Tactic.IntervalCases

/-!
# The two uncut exponential jets have polynomial Gaussian majorants,
L2231–2236.
-/

public section

namespace SigmaModel.DriftFoldedJets.FoldedSetup

open LiftFlatScore MeasureTheory DriftFiniteConditionalAux
open scoped Matrix Kronecker

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (D : FoldedSetup s d Y)

theorem parent_exp_bound (v : Y → Amb d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ q : ℕ, ∀ z,
      LiftFlatScore.JetAt 4 (parentExp D.I v D.κ · z) 0 (B*(1+‖z‖)^q) := by
  apply exponential_polynomial_jet_bound
    (fun g z => parentPhase D.I v D.κ g (parentSample D.I v z g))
    (fun z => parent_phase_sample_smooth D.I v D.exactData z)
    (fun z => (D.phase_parent_start v z).1) (fun z => (D.phase_parent_start v z).2)
  intro j hj
  obtain ⟨p,hp⟩ := finite_term_eval_poly D.I j (pole d) (fun y => liftTail (v y))
  refine ⟨MvPolynomial.C (j.factorial:ℝ)*p, fun z => ?_⟩
  rw [map_mul,MvPolynomial.eval_C,← hp z]
  change _ = (j.factorial : ℝ) * ∑ y, (D.I.term j y).eval (noiseLegs v z)
  rw [← D.phase_parent_coeff v z j hj]
  unfold driftFiniteCoeff
  field_simp

theorem joint_coeff_polynomial (v : Y → Amb d) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ p : MvPolynomial (Site s s × Fin (d+1)) ℝ, ∀ z,
      D.jointCoeff k v (noiseTail z) = p.eval z := by
  have h := joint_path D.data (fun _ z => D.data.u 0 v (noiseTail z)) (fun _ _ => v)
    (fun x i => by
      change PolyPath 2 (fun _ z => prediction (D.data.P 0) v x i + z (x,i.succ))
      exact (PolyPath.const _).add (PolyPath.coord _))
    (fun y i => PolyPath.const (v y i))
  exact h.coeff_polynomial k hk

theorem common_exp_bound (v : Y → Amb d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ q : ℕ, ∀ z,
      LiftFlatScore.JetAt 4 (commonExp D.I v D.κ · z) 0 (B*(1+‖z‖)^q) := by
  apply exponential_polynomial_jet_bound
    (fun g z => commonPhase D.I v D.κ g (D.commonSample v z))
    (fun z => ((common_phase_smooth D.I v D.κ).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt)
    (fun z => (D.common_phase_start v z).1) (fun z => (D.common_phase_start v z).2)
  intro j hj
  interval_cases j
  · exact ⟨0,fun z => by simp [(D.common_phase_start v z).1]⟩
  · exact ⟨0,fun z => by simp [iteratedDeriv_one,(D.common_phase_start v z).2]⟩
  · obtain ⟨p,hp⟩ := D.joint_coeff_polynomial v 1 (.inl rfl)
    refine ⟨MvPolynomial.C 2 * (MvPolynomial.C (driftFiniteCoeff 1 (coarseTime D.I v) -
      driftFiniteCoeff 1 (DriftFiniteJoint.scaledArea v)) - p), fun z => ?_⟩
    have h := D.common_phase_coeff v z 1 (by decide)
    change iteratedDeriv 2 _ 0 / 2 = driftFiniteCoeff 1 (coarseTime D.I v) -
      D.jointCoeff 1 v (noiseTail z) - driftFiniteCoeff 1 (DriftFiniteJoint.scaledArea v) at h
    simp only [map_mul,map_sub,MvPolynomial.eval_C,← hp z]
    linarith
  · exact ⟨0,fun z => by rw [D.common_phase_odd v z]; simp⟩
  · obtain ⟨p,hp⟩ := D.joint_coeff_polynomial v 2 (.inr rfl)
    refine ⟨MvPolynomial.C 24 * (MvPolynomial.C (driftFiniteCoeff 2 (coarseTime D.I v) -
      driftFiniteCoeff 2 (DriftFiniteJoint.scaledArea v)) - p), fun z => ?_⟩
    have h := D.common_phase_coeff v z 2 (by decide)
    change iteratedDeriv 4 _ 0 / 24 = driftFiniteCoeff 2 (coarseTime D.I v) -
      D.jointCoeff 2 v (noiseTail z) - driftFiniteCoeff 2 (DriftFiniteJoint.scaledArea v) at h
    simp only [map_mul,map_sub,MvPolynomial.eval_C,← hp z]
    linarith

theorem noise_moments (q : ℕ) :
    Integrable (fun z : Site s s × Fin (d+1) → ℝ => (1+‖z‖)^q) (compareLaw D.I) := by
  let S := Matrix.of D.I.ops.cov ⊗ₖ (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
  have hS : S.PosSemidef := D.exactData.covariance.posSemidef.kronecker Matrix.PosSemidef.one
  let K := ∑ i, |S i i|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiag (i : Site s s × Fin (d+1)) : S i i ≤ K :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |S j j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨B,hB,hMom⟩ := Bg.GaussianPolynomialMoment.proof q
  have hi := (hMom S K hS hK hdiag).1
  have hm : Measurable (WithLp.ofLp :
      EuclideanSpace ℝ (Site s s × Fin (d+1)) → Site s s × Fin (d+1) → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).continuous.measurable
  unfold compareLaw Bg.gaussianCoords
  apply (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr
  refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  change ‖(1+‖WithLp.ofLp x‖)^q‖ ≤ (1+‖x‖)^q
  rw [Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    (PiLp.norm_apply_le x)) 1

end

end SigmaModel.DriftFoldedJets.FoldedSetup




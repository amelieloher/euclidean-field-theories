module

public import SigmaModel.Proofs.Drift.FoldedJets.FoldedJetBounds
public import SigmaModel.Proofs.Drift.FoldedJets.CumulantAlgebra
public import SigmaModel.Proofs.Drift.FoldedJets.NoiseMarginal

/-!
# Equality of the two Gaussian cumulants before integrating the external field,
L2231–2236 and L2296–2302.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets.FoldedSetup

open MeasureTheory Filter DriftFiniteJoint DriftFiniteConditionalAux
open scoped Matrix Kronecker

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (D : FoldedSetup s d Y)

abbrev NoiseSpace (s d : ℕ) [NeZero s] := Site s s × Fin (d+1) → ℝ

def parentTerm (j : ℕ) (v : Y → Amb d) (z : NoiseSpace s d) : ℝ :=
  ∑ y, (D.I.term j y).eval (noiseLegs v z)

def commonTerm (k : ℕ) (v : Y → Amb d) (z : NoiseSpace s d) : ℝ :=
  driftFiniteCoeff k (coarseTime D.I v) - D.jointCoeff k v (noiseTail z) -
    driftFiniteCoeff k (scaledArea v)

theorem parent_term_polynomial (v : Y → Amb d) (j : ℕ) :
    ∃ p : MvPolynomial (Site s s × Fin (d+1)) ℝ, ∀ z, D.parentTerm j v z = p.eval z :=
  finite_term_eval_poly D.I j (pole d) (fun y => liftTail (v y))

theorem common_term_polynomial (v : Y → Amb d) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∃ p : MvPolynomial (Site s s × Fin (d+1)) ℝ, ∀ z, D.commonTerm k v z = p.eval z := by
  obtain ⟨p,hp⟩ := D.joint_coeff_polynomial v k hk
  refine ⟨MvPolynomial.C (driftFiniteCoeff k (coarseTime D.I v) -
    driftFiniteCoeff k (scaledArea v)) - p, fun z => ?_⟩
  simp only [map_sub,MvPolynomial.eval_C,← hp z,commonTerm]
  ring

theorem parent_exponential_read (v : Y → Amb d) (z : NoiseSpace s d) :
    iteratedDeriv 2 (parentExp D.I v D.κ · z) 0 = 2*D.parentTerm 2 v z ∧
    iteratedDeriv 4 (parentExp D.I v D.κ · z) 0 =
      24*(D.parentTerm 4 v z+(D.parentTerm 2 v z)^2/2) := by
  have h := exp_jet_two_four _ (parent_phase_sample_smooth D.I v D.exactData z)
    (D.phase_parent_start v z).1 (D.phase_parent_start v z).2
  have h₂ := D.phase_parent_coeff v z 2 (by decide)
  have h₄ := D.phase_parent_coeff v z 4 (by decide)
  change iteratedDeriv 2 _ 0 / 2 = D.parentTerm 2 v z at h₂
  change iteratedDeriv 4 _ 0 / 24 = D.parentTerm 4 v z at h₄
  have ha : iteratedDeriv 2 (fun g => parentPhase D.I v D.κ g (parentSample D.I v z g)) 0 =
      2*D.parentTerm 2 v z := by linarith [h₂]
  have hb : iteratedDeriv 4 (fun g => parentPhase D.I v D.κ g (parentSample D.I v z g)) 0 =
      24*D.parentTerm 4 v z := by linarith [h₄]
  exact ⟨h.1.trans ha,h.2.trans (by rw [ha,hb]; ring)⟩

theorem common_exponential_read (v : Y → Amb d) (z : NoiseSpace s d) :
    iteratedDeriv 2 (commonExp D.I v D.κ · z) 0 = 2*D.commonTerm 1 v z ∧
    iteratedDeriv 4 (commonExp D.I v D.κ · z) 0 =
      24*(D.commonTerm 2 v z+(D.commonTerm 1 v z)^2/2) := by
  have hs : ContDiffAt ℝ 4 (fun g => commonPhase D.I v D.κ g (D.commonSample v z)) 0 :=
    (((common_phase_smooth D.I v D.κ).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt)
  have h := exp_jet_two_four _ hs
    (D.common_phase_start v z).1 (D.common_phase_start v z).2
  have h₂ := D.common_phase_coeff v z 1 (by decide)
  have h₄ := D.common_phase_coeff v z 2 (by decide)
  change iteratedDeriv 2 _ 0 / 2 = D.commonTerm 1 v z at h₂
  change iteratedDeriv 4 _ 0 / 24 = D.commonTerm 2 v z at h₄
  have ha : iteratedDeriv 2 (fun g => commonPhase D.I v D.κ g (D.commonSample v z)) 0 =
      2*D.commonTerm 1 v z := by linarith [h₂]
  have hb : iteratedDeriv 4 (fun g => commonPhase D.I v D.κ g (D.commonSample v z)) 0 =
      24*D.commonTerm 2 v z := by linarith [h₄]
  exact ⟨h.1.trans ha,h.2.trans (by rw [ha,hb]; ring)⟩

private theorem polynomial_integrable (f : NoiseSpace s d → ℝ)
    (hf : ∃ p : MvPolynomial (Site s s × Fin (d+1)) ℝ, ∀ z, f z = p.eval z) :
    Integrable f (compareLaw D.I) ∧ Integrable (fun z => f z^2) (compareLaw D.I) := by
  obtain ⟨p,hp⟩ := hf
  constructor
  · exact (Bg.WickStep.integrableEval _ p).congr (Eventually.of_forall fun z => (hp z).symm)
  · exact (Bg.WickStep.integrableEval _ (p^2)).congr
      (Eventually.of_forall fun z => by
        change (p^2).eval z = f z^2
        rw [hp,map_pow])

theorem cumulants_match (v : Y → Amb d) :
    let μ := compareLaw D.I
    let P := D.parentTerm
    let C := D.commonTerm
    (-(∫ z, P 2 v z ∂μ)) = -(∫ z, C 1 v z ∂μ) ∧
    -(∫ z, P 4 v z ∂μ) - ((∫ z, P 2 v z ^ 2 ∂μ) - (∫ z, P 2 v z ∂μ)^2)/2 =
      -(∫ z, C 2 v z ∂μ) - ((∫ z, C 1 v z ^ 2 ∂μ) - (∫ z, C 1 v z ∂μ)^2)/2 := by
  dsimp only
  have : IsProbabilityMeasure (compareLaw D.I : Measure (NoiseSpace s d)) := by
    unfold compareLaw
    infer_instance
  have h₂ := phase_jet_comparison D.I v D.κ D.exactData
    (D.parent_exp_bound v) (D.common_exp_bound v) D.noise_moments 2 (by decide)
  have h₄ := phase_jet_comparison D.I v D.κ D.exactData
    (D.parent_exp_bound v) (D.common_exp_bound v) D.noise_moments 4 (by decide)
  simp_rw [fun z => (D.parent_exponential_read v z).1,
    fun z => (D.common_exponential_read v z).1,integral_const_mul] at h₂
  simp_rw [fun z => (D.parent_exponential_read v z).2,
    fun z => (D.common_exponential_read v z).2,integral_const_mul] at h₄
  have hP := polynomial_integrable D _ (D.parent_term_polynomial v 2)
  have hP' := polynomial_integrable D _ (D.parent_term_polynomial v 4)
  have hC := polynomial_integrable D _ (D.common_term_polynomial v 1 (.inl rfl))
  have hC' := polynomial_integrable D _ (D.common_term_polynomial v 2 (.inr rfl))
  exact cumulant_comparison _ _ _ _ _ hP.1 hP'.1 hP.2 hC.1 hC'.1 hC.2
    (by linarith) (by linarith)

end

end SigmaModel.DriftFoldedJets.FoldedSetup


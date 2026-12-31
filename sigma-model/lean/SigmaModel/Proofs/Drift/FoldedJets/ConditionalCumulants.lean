module

public import SigmaModel.Proofs.Drift.FoldedJets.CumulantComparison
import all SigmaModel.Proofs.Drift.FiniteConditional.Proof
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Scalar coefficient agreement of the effective and formal actions,
L2231–2236 and L2296–2302.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets.FoldedSetup

open MeasureTheory Filter DriftFiniteJoint DriftFiniteConditionalAux
open scoped Matrix Kronecker

noncomputable section

variable {s d : ℕ} [NeZero s] {Y : Type} [Fintype Y] [AddCommGroup Y]
    [DecidableEq Y] (D : FoldedSetup s d Y)

theorem tail_law : (compareLaw D.I : Measure (NoiseSpace s d)).map noiseTail = D.data.ν 0 := by
  unfold compareLaw Data.ν Data.cov
  rw [D.cov_zero]
  exact gaussian_tail _ D.exactData.covariance

theorem tail_integral (f : (Site s s × Fin d → ℝ) → ℝ)
    (hf : Measurable f) :
    (∫ z, f (noiseTail z) ∂(compareLaw D.I : Measure (NoiseSpace s d))) =
      ∫ z, f z ∂D.data.ν 0 := by
  have hm : Measurable (noiseTail : NoiseSpace s d → (Site s s × Fin d → ℝ)) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply (i.1,i.2.succ)
  rw [← D.tail_law, integral_map hm.aemeasurable hf.aestronglyMeasurable]

theorem joint_coeff_measurable (v : Y → Amb d) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    Measurable (D.jointCoeff k v) := by
  have h := joint_path D.data (fun _ z => D.data.u 0 v z) (fun _ _ => v)
    (fun x i => by
      change PolyPath 2 (fun _ z => prediction (D.data.P 0) v x i + z (x,i))
      exact (PolyPath.const _).add (PolyPath.coord _))
    (fun y i => PolyPath.const (v y i))
  obtain ⟨p,hp⟩ := h.coeff_polynomial k hk
  rw [show D.jointCoeff k v = (fun z => p.eval z) from funext hp]
  exact (MvPolynomial.continuous_eval p).measurable

theorem common_cumulants (v : Y → Amb d) :
    let μ : Measure (NoiseSpace s d) := compareLaw D.I
    let C := D.commonTerm
    (-(∫ z, C 1 v z ∂μ)) = driftFiniteCoeff 1 (D.data.e v) +
      driftFiniteCoeff 1 (scaledArea v) - driftFiniteCoeff 1 (coarseTime D.I v) ∧
    -(∫ z, C 2 v z ∂μ) - ((∫ z, C 1 v z ^ 2 ∂μ) - (∫ z, C 1 v z ∂μ)^2)/2 =
      driftFiniteCoeff 2 (D.data.e v) + driftFiniteCoeff 2 (scaledArea v) -
        driftFiniteCoeff 2 (coarseTime D.I v) := by
  dsimp only
  let μ : Measure (NoiseSpace s d) := compareLaw D.I
  have : IsProbabilityMeasure μ := by unfold μ compareLaw; infer_instance
  let W (k : ℕ) (z : NoiseSpace s d) := D.jointCoeff k v (noiseTail z)
  let a (k : ℕ) := driftFiniteCoeff k (coarseTime D.I v) - driftFiniteCoeff k (scaledArea v)
  have hW (k : ℕ) (hk : k = 1 ∨ k = 2) :
      Integrable (W k) μ ∧ Integrable (fun z => W k z^2) μ := by
    obtain ⟨p,hp⟩ := D.joint_coeff_polynomial v k hk
    exact ⟨(Bg.WickStep.integrableEval _ p).congr
      (Eventually.of_forall fun z => (hp z).symm),
      (Bg.WickStep.integrableEval _ (p^2)).congr
        (Eventually.of_forall fun z => by dsimp only [W]; rw [hp,map_pow])⟩
  have he (k : ℕ) : D.commonTerm k v = fun z => a k-W k z := by
    funext z
    unfold commonTerm a W
    ring
  have hmean (k : ℕ) (hk : k = 1 ∨ k = 2) : (∫ z, D.commonTerm k v z ∂μ) =
      a k - ∫ z, W k z ∂μ := by
    rw [he,integral_sub (integrable_const _) (hW k hk).1]
    simp
  have hvar := second_moment_shift μ (W 1) (hW 1 (.inl rfl)).1
    (hW 1 (.inl rfl)).2 (a 1)
  simp_rw [← congrFun (he 1)] at hvar
  have hcond := D.data.conditional_at v
  change (∫ z, D.jointCoeff 1 v z ∂D.data.ν 0) = _ ∧
    (∫ z, D.jointCoeff 2 v z ∂D.data.ν 0) -
      ((∫ z, D.jointCoeff 1 v z^2 ∂D.data.ν 0) -
        (∫ z, D.jointCoeff 1 v z ∂D.data.ν 0)^2)/2 = _ at hcond
  have h₁ := D.tail_integral _ (D.joint_coeff_measurable v 1 (.inl rfl))
  have h₂ := D.tail_integral _ (D.joint_coeff_measurable v 2 (.inr rfl))
  have h₁₂ := D.tail_integral _ ((D.joint_coeff_measurable v 1 (.inl rfl)).pow_const 2)
  change (∫ z, W 1 z ∂μ) = _ at h₁
  change (∫ z, W 2 z ∂μ) = _ at h₂
  change (∫ z, W 1 z^2 ∂μ) = _ at h₁₂
  constructor
  · change -(∫ z, D.commonTerm 1 v z ∂μ) = _
    rw [hmean 1 (.inl rfl),h₁,hcond.1]
    unfold a
    ring
  · change -(∫ z, D.commonTerm 2 v z ∂μ) -
      ((∫ z, D.commonTerm 1 v z^2 ∂μ) - (∫ z, D.commonTerm 1 v z ∂μ)^2)/2 = _
    rw [hmean 2 (.inr rfl),hvar,h₁,h₂,h₁₂]
    unfold a
    linarith [hcond.2]

theorem formal_cumulants (v : Y → Amb d) :
    (∑ y, driftEvalFormalOuter (D.I.second y) v) =
      driftFiniteCoeff 1 (D.data.e v) + driftFiniteCoeff 1 (scaledArea v) -
        driftFiniteCoeff 1 (coarseTime D.I v) ∧
    (∑ y, driftEvalFormalOuter (D.I.fourth y) v) =
      driftFiniteCoeff 2 (D.data.e v) + driftFiniteCoeff 2 (scaledArea v) -
        driftFiniteCoeff 2 (coarseTime D.I v) := by
  have he : ‖pole d‖ = 1 := by simp [pole]
  have hv (y : Y) : inner ℝ (pole d) (liftTail (v y)) = 0 := by rw [pole_inner]; rfl
  have h₂ := second_total_dim D.I D.hn (pole d) (fun y => liftTail (v y))
    D.exactData.covariance.posSemidef he hv
  have h₄ := fourth_total_dim D.I D.hn (pole d) (fun y => liftTail (v y))
    D.exactData.covariance.posSemidef he hv
  obtain ⟨h₁,h₂'⟩ := D.cumulants_match v
  obtain ⟨h₃,h₄'⟩ := D.common_cumulants v
  exact ⟨h₂.trans (h₁.trans h₃),h₄.trans (h₂'.trans h₄')⟩

end

end SigmaModel.DriftFoldedJets.FoldedSetup

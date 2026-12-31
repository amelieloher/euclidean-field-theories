module

public import Phi44.Proofs.S12.Average.ScoreGradient
public import Phi44.Proofs.S12.Average.IntegratedScore
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm

/-!
# Posterior gradient bounds on the chain

The score estimate is applied to the one-step posterior in its native
types and integrated against the observation law (paper lines 4254–4256).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem score_cast_embedding {A B : ℕ} (h : A = B) :
    MeasurableEmbedding (castField h : TorusField A → TorusField B) := by
  subst B
  exact MeasurableEmbedding.id

private theorem score_variance_cast {A B : ℕ} (h : A = B) (μ : Measure (TorusField A))
    (F : TorusField B → ℂ) : varianceC (μ.map (castField h)) F = varianceC μ (F ∘ castField h) := by
  subst B
  change varianceC (μ.map id) F = varianceC μ F
  rw [Measure.map_id]

private theorem score_cond_step (Ch : ObservationChain) (e : ℕ) (he : e ≤ Ch.M)
    (F : TorusField (Ch.extSide e) → ℂ) :
    Ch.condExpUp e 1 (by omega) F = fun s => ∫ z, F z ∂Ch.stepLaw e he s := by
  unfold ObservationChain.condExpUp
  rfl

/-- At every step the output derivative is bounded by the input
second moment. The same constant applies to the spin and block steps. -/
public theorem chain_score_step (hBL : BrascampLieb.Stmt) (hW : SpinPotential.Regular.Stmt)
    (hCons : ChainConsistency.Stmt) (hDom : ChainDomination.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (hb : Odd b) (hm : -1 ≤ mass)
    {c : ℝ} (hc : 0 < c) :
    let Ch := depthChain b Q M mass g
    (∀ j (hj : j < M), HasBoundedHigherDerivs (Ch.stepEnergy j hj) ∧
      ∀ s, HessianGE (c * ((b : ℝ) ^ 2)⁻¹) (conditionalPotential b (Ch.stepEnergy j hj) s)) →
    ∀ e (he : e ≤ M), ∀ (F : TorusField (Ch.extSide e) → ℂ),
    MemLp F 2 (Ch.extLaw e) →
    ∀ (G : TorusField (Ch.extSide (e + 1)) → TorusSite (Ch.extSide (e + 1)) → ℂ),
      IsWeakGrad (Ch.extLaw (e + 1)) (Ch.condExpUp e 1 (by change e + 1 ≤ M + 1; omega) F) G →
      (∀ s y, G s y = partialAt (Ch.condExpUp e 1 (by change e + 1 ≤ M + 1; omega) F) y s) →
      (∑ y, ∫ s, ‖G s y‖ ^ 2 ∂Ch.extLaw (e + 1)) ≤
        max (64 ^ 2 / 63 : ℝ) c⁻¹ * ∫ z, ‖F z‖ ^ 2 ∂Ch.extLaw e := by
  intro Ch hC e he F hF G hG hgrad
  let L := Ch.stepLaw e he
  let ν := Ch.extLaw (e + 1)
  obtain ⟨hL, hμ⟩ := TwoGrad.backward_step_marginal hCons b Q M mass g hg e he
  let P : Kernel (TorusField (Ch.extSide (e + 1))) (TorusField (Ch.extSide e)) := ⟨L, hL⟩
  have hP : (P ∘ₘ ν) = Ch.extLaw e := hμ
  have hDom' (s : TorusField (Ch.extSide (e + 1))) : IsProbabilityMeasure (P s) ∧
      ∃ k : ℝ≥0∞, k < ∞ ∧ P s ≤ k • Ch.extLaw e := by
    have hh := hDom b Q M mass g hg e 0 (by omega) s
    have heq : Ch.stepLawUp e 1 (by change e + 1 ≤ M + 1; omega) s = P s := Measure.bind_dirac
    exact heq ▸ hh
  let : IsMarkovKernel P := ⟨fun s => (hDom' s).1⟩
  have hFs (s : TorusField (Ch.extSide (e + 1))) : MemLp F 2 (P s) := by
    obtain ⟨k, hk, hs⟩ := (hDom' s).2
    exact hF.of_measure_le_smul hk.ne hs
  let A := max (64 ^ 2 / 63 : ℝ) c⁻¹
  have hA : 0 ≤ A := le_max_of_le_left (by positivity)
  have hpoint (s : TorusField (Ch.extSide (e + 1))) :
      (∑ y, ‖G s y‖ ^ 2) ≤ A * varianceC (P s) F := by
    have hv : 0 ≤ varianceC (P s) F := integral_nonneg fun _ => sq_nonneg _
    have hG' (y : TorusSite (Ch.extSide (e + 1))) :
        G s y = partialAt (fun s => ∫ z, F z ∂P s) y s := by
      exact (hgrad s y).trans
        (congrArg (fun f => partialAt f y s) (score_cond_step Ch e he F))
    simp_rw [hG']
    cases e with
    | zero =>
      have h := spin_posterior_gradient_le hBL hW hg hm F hFs s
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hv)
    | succ j =>
      let N := Ch.side (j + 1)
      let E := Ch.stepEnergy j (show j < M from he)
      let τ := conditionalLaw b E
      let S : TorusField (b * N) → TorusField (Ch.extSide (j + 1)) :=
        castField (Ch.side_step j he).symm
      let F' := F ∘ S
      have hS : MeasurableEmbedding S := score_cast_embedding _
      have hPstep (s : TorusField N) : P s = (τ s).map S := rfl
      have hF' (s : TorusField N) : MemLp F' 2 (τ s) :=
        hS.memLp_map_measure_iff.mp (hPstep s ▸ hFs s)
      have hh := block_posterior_gradient_le hBL hb E (hC j he).1 hc (hC j he).2 F' hF' s
      have hEq : (fun s => ∫ z, F z ∂P s) = fun s => ∫ z, F' z ∂τ s := by
        funext s
        exact (congrArg (fun μ => ∫ z, F z ∂μ) (hPstep s)).trans (hS.integral_map F)
      have hVar : varianceC (P s) F = varianceC (τ s) F' := by
        exact (congrArg (fun μ => varianceC μ F) (hPstep s)).trans (score_variance_cast _ _ _)
      rw [hEq]
      exact hh.trans (hVar ▸ mul_le_mul_of_nonneg_right (le_max_right ..) hv)
  have h := integrated_posterior_score ν P F (hP.symm ▸ hF) hFs G hG.2.1 hA hpoint
  rwa [hP] at h

end Phi44.Proofs.Average

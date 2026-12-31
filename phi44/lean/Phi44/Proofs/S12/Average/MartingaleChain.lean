module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Proofs.S12.Average.VarianceLink
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# The one-step martingale estimate for the actual chain

Integrate the conditional variance inequality in (T2) over the
coarser marginal. This gives the terms summed in Step 4, line 4258.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem stepLawUp_one (Ch : ObservationChain) (e : ℕ) (he : e ≤ Ch.M)
    (s : TorusField (Ch.extSide (e + 1))) :
    Ch.stepLawUp e 1 (by omega) s = Ch.stepLaw e he s := by
  change (Ch.stepLaw e he s).bind Measure.dirac = _
  exact Measure.bind_dirac

/-- The conditional variance term in (T2) controls the decrease in
the variance of a row across a reverse step. -/
public theorem variance_step_of_condVar (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e : ℕ) (he : e ≤ M) :
    let Ch := depthChain b Q M mass g
    let h := show e + 1 ≤ Ch.M + 1 by change e + 1 ≤ M + 1; omega
    let μ := Ch.extLaw e
    let ν := Ch.extLaw (e + 1)
    ∀ (F : TorusField (Ch.extSide e) → ℂ) (G : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ),
      IsWeakGrad μ F G →
      ∀ C : ℝ, 0 ≤ C →
      (∀ s, Ch.condVarUp e 1 h F s ≤ ENNReal.ofReal C *
        Ch.condSqUp e 1 h (fun φ => ∑ u, ‖G φ u‖ₑ ^ 2) s) →
      varianceC μ F ≤ C * ∑ u, ∫ φ, ‖G φ u‖ ^ 2 ∂μ +
        varianceC ν (Ch.condExpUp e 1 h F) := by
  intro Ch h μ ν F G hFG C hC hVar
  let L := Ch.stepLaw e (show e ≤ Ch.M from he)
  obtain ⟨hL, hμ⟩ := TwoGrad.backward_step_marginal hCons b Q M mass g hg e he
  let P : Kernel (TorusField (Ch.extSide (e + 1))) (TorusField (Ch.extSide e)) := ⟨L, hL⟩
  have hP : (P ∘ₘ ν) = μ := hμ
  have hS (s : TorusField (Ch.extSide (e + 1))) :
      IsProbabilityMeasure (P s) ∧ ∃ c : ℝ≥0∞, c < ∞ ∧ P s ≤ c • μ := by
    have hh := hDom b Q M mass g hg e 0 h s
    rwa [stepLawUp_one Ch e he s] at hh
  let : IsMarkovKernel P := ⟨fun s => (hS s).1⟩
  let : IsProbabilityMeasure ν := ((hD b Q M mass g hg).2.2.1 e he).isProbabilityMeasure
  have hL₂ (s : TorusField (Ch.extSide (e + 1))) {f : TorusField (Ch.extSide e) → ℂ}
      (hf : MemLp f 2 μ) : MemLp f 2 (P s) := by
    obtain ⟨c, hct, hc⟩ := (hS s).2
    exact hf.of_measure_le_smul hct.ne hc
  have hm := (TwoGrad.condExpUp_memLp hD hCons b Q M mass g hg e 1 h F hFG.1).1
  have hmean : MemLp (fun s => ∫ φ, F φ ∂P s) 2 ν := hm
  have hreal (s : TorusField (Ch.extSide (e + 1))) :
      varianceC (P s) F ≤ C * ∑ u, ∫ φ, ‖G φ u‖ ^ 2 ∂P s := by
    let : IsProbabilityMeasure (P s) := (hS s).1
    have hG u := hL₂ s (hFG.2.1 u)
    have hgu (u : TorusSite (Ch.extSide e)) :
        AEMeasurable (fun φ => ‖G φ u‖ₑ ^ 2) (P s) := (hG u).aemeasurable.enorm.pow_const _
    have hv (u : TorusSite (Ch.extSide e)) : Integrable (fun φ => ‖G φ u‖ ^ 2) (P s) :=
      OneForm.integrableNormSq (hG u)
    have hh := hVar s
    unfold ObservationChain.condVarUp at hh
    rw [stepLawUp_one Ch e he s] at hh
    change (∫⁻ φ, ‖F φ - ∫ w, F w ∂P s‖ₑ ^ 2 ∂P s) ≤
      ENNReal.ofReal C * ∫⁻ φ, ∑ u, ‖G φ u‖ₑ ^ 2 ∂P s at hh
    rw [lintegral_centered_sq (P s) (hL₂ s hFG.1), lintegral_finsetSum' _ (fun u _ => hgu u)] at hh
    have hNorm u : (∫⁻ φ, ‖G φ u‖ₑ ^ 2 ∂P s) = ENNReal.ofReal (∫ φ, ‖G φ u‖ ^ 2 ∂P s) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hv u) (ae_of_all _ fun _ => sq_nonneg _)]
      exact lintegral_congr fun φ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hn (u : TorusSite (Ch.extSide e)) : 0 ≤ ∫ φ, ‖G φ u‖ ^ 2 ∂P s :=
      integral_nonneg fun _ => sq_nonneg _
    simp_rw [hNorm] at hh
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => hn u), ← ENNReal.ofReal_mul hC] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Finset.sum_nonneg fun u _ => hn u))).mp hh
  have hh := variance_step_le ν P F (hP.symm ▸ hFG.1) (ae_of_all _ fun s => hL₂ s hFG.1)
    hmean G (fun u => hP.symm ▸ hFG.2.1 u) C (ae_of_all _ hreal)
  rwa [hP] at hh

end Phi44.Proofs.Average

module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.KernelDuality
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Signed integrals under the posterior

The recursive backward expectation is the integral against the
posterior used in (T2) and in Step 6. The signed-integral identity
holds on the set where the conditional integrals are genuine.
-/

open Filter MeasureTheory ProbabilityTheory

namespace Phi44.Proofs.TwoGrad

/-- Identify the backward expectation with integration under the
composed posterior, retaining conditional square integrability. -/
public theorem condExpUp_ae_posterior (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ f : TorusField (C.extSide e) → ℂ, MemLp f 2 (C.extLaw e) →
      ∀ᵐ y ∂C.extLaw (e + d), MemLp f 2 (C.stepLawUp e d he y) ∧
        C.condExpUp e d he f y = ∫ x, f x ∂C.stepLawUp e d he y := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f hf
  induction d with
  | zero =>
    apply ae_of_all
    intro y
    change MemLp f 2 (Measure.dirac y) ∧ f y = ∫ x, f x ∂Measure.dirac y
    refine ⟨(memLp_const (f y)).ae_eq ?_, integral_dirac _ _ |>.symm⟩
    filter_upwards [(ae_dirac_iff (measurableSet_singleton y)).mpr (show y ∈ ({y} : Set _) from rfl)] with x hx
    rw [Set.mem_singleton_iff.mp hx]
  | succ d ih =>
    have hd : e + d ≤ M := by omega
    let hprev : e + d ≤ C.M + 1 := by change e + d ≤ M + 1; omega
    obtain ⟨hm, hp, _⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e d hprev
    obtain ⟨hm', hprob', hb'⟩ := backwardLaw_marginal hD hCons b Q M mass g hg e (d + 1) he
    obtain ⟨hs, hbs⟩ := backward_step_marginal hCons b Q M mass g hg (e + d) hd
    have hsP (y : TorusField (C.extSide (e + d + 1))) :
        IsProbabilityMeasure (C.stepLaw (e + d) hd y) := by
      have hh := (backwardLaw_marginal hD hCons b Q M mass g hg (e + d) 1 he).2.1 y
      change IsProbabilityMeasure ((C.stepLaw (e + d) hd y).bind Measure.dirac) at hh
      rwa [Measure.bind_dirac] at hh
    let k : Kernel (TorusField (C.extSide (e + d + 1))) (TorusField (C.extSide e)) :=
      ⟨C.stepLawUp e (d + 1) he, hm'⟩
    have _hk : IsMarkovKernel k := ⟨hprob'⟩
    have hmem : MemLp f 2 (k ∘ₘ C.extLaw (e + d + 1)) := by
      change MemLp f 2 (((depthChain b Q M mass g).extLaw (e + (d + 1))).bind
        ((depthChain b Q M mass g).stepLawUp e (d + 1) (by change e + (d + 1) ≤ M + 1; omega)))
      rwa [hb']
    have hiter := ih hprev
    rw [← hbs] at hiter
    have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hmeas : ∀ᵐ y ∂C.extLaw (e + d + 1), AEMeasurable f (C.stepLawUp e (d + 1) he y) :=
      hm'.aemeasurable.ae_of_bind hmem.aestronglyMeasurable.aemeasurable
    filter_upwards [Measure.ae_integrable_of_integrable_comp hsq, hmeas,
      Measure.ae_ae_of_ae_bind hs.aemeasurable hiter] with y hfy hfmeas hyv
    have hfy' : MemLp f 2 (C.stepLawUp e (d + 1) he y) :=
      (memLp_two_iff_integrable_sq_norm hfmeas.aestronglyMeasurable).mpr hfy
    refine ⟨hfy', ?_⟩
    have := hsP y
    have _hyP := hprob' y
    change (∫ x, C.condExpUp e d hprev f x ∂C.stepLaw (e + d) hd y) =
      ∫ x, f x ∂(C.stepLaw (e + d) hd y).bind (C.stepLawUp e d hprev)
    exact (integral_congr_ae (hyv.mono fun _ hz => hz.2)).trans
      (integral_probability_bind _ _ hm hp f (hfy'.integrable (by norm_num))).symm

end Phi44.Proofs.TwoGrad

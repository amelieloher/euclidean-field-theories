module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionKernels
import Phi44.Proofs.S8b.Exports.PredictionDuality
import Phi44.Proofs.S8b.Exports.PredictionStepPairing
import Phi44.Proofs.S8b.Exports.PredictionContraction
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Prediction pairings along the observation chain

Iterate the one-step duality to move a wave pairing from a retained
level back to the spins, as in Proposition 8.22, paper line 2682.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs


private theorem local_backward_step_marginal (_hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (C.stepLaw e he) ∧ (C.extLaw (e + 1)).bind (C.stepLaw e he) = C.extLaw e := by
  let C := depthChain b Q M mass g
  obtain ⟨hmF, hmB⟩ := exports_measurable_step_joint_kernels b Q M mass g e he
  have hm : Measurable (C.stepLaw e he) := by
    have hh := (Measure.measurable_map _ measurable_fst).comp hmB
    convert hh using 1
    funext y
    simp only [Function.comp_apply]
    rw [Measure.map_map measurable_fst measurable_prodMk_right]
    exact (Measure.map_id).symm
  refine ⟨hm, ?_⟩
  have hJ := hCons b Q M mass g hg e he
  have hμ := (congrArg (fun μ => μ.map Prod.fst) hJ.symm).trans
    (exports_forward_graph_fst _ _ hmF (exports_stepForward_probability C e he))
  change (C.extLaw (e + 1)).bind (C.stepLaw e he) = _
  rw [← hμ]
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply measurable_fst hs,
    Measure.bind_apply (measurable_fst hs) hmB.aemeasurable]
  apply lintegral_congr
  intro y
  exact (Measure.map_apply measurable_prodMk_right (measurable_fst hs)).symm

/-- The recursive backward conditional expectation is (L²)-contractive. -/
public theorem exports_condExpUp_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide e) → ℂ), MemLp f 2 (C.extLaw e) →
      MemLp (C.condExpUp e d he f) 2 (C.extLaw (e + d)) ∧
        sqNorm (C.extLaw (e + d)) (C.condExpUp e d he f) ≤ sqNorm (C.extLaw e) f := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f hf
  induction d with
  | zero => exact ⟨hf, le_rfl⟩
  | succ d ih =>
    have hd : e + d ≤ M := by omega
    obtain ⟨hm, hb⟩ := local_backward_step_marginal hD hCons b Q M mass g hg (e + d) hd
    obtain ⟨ihp, ihb⟩ := ih (by omega)
    have hm' : MemLp (C.condExpUp e d (by change e + d ≤ M + 1; omega) f) 2
        ((C.extLaw (e + d + 1)).bind (C.stepLaw (e + d) hd)) := hb.symm ▸ ihp
    have hmass (φ) : C.stepLaw (e + d) hd φ Set.univ ≤ 1 :=
      (exports_stepLaw_probability hD b Q M mass g hg (e + d) hd φ).measure_univ.le
    obtain ⟨hp, hn⟩ := exports_kernel_contraction _ _ hm hmass _ hm'
    refine ⟨hp, ?_⟩
    exact hn.trans (hb.symm ▸ ihb)


private theorem exports_forward_step_marginal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (C.stepForward e he) ∧ (C.extLaw e).bind (C.stepForward e he) = C.extLaw (e + 1) := by
  let C := depthChain b Q M mass g
  obtain ⟨hmF, hmB⟩ := exports_measurable_step_joint_kernels b Q M mass g e he
  have hm : Measurable (C.stepForward e he) := by
    have hh := (Measure.measurable_map _ measurable_snd).comp hmF
    convert hh using 1
    funext x
    simp only [Function.comp_apply]
    rw [Measure.map_map measurable_snd measurable_prodMk_left]
    exact (Measure.map_id).symm
  refine ⟨hm, ?_⟩
  have hJ := hCons b Q M mass g hg e he
  have hB := exports_stepLaw_probability hD b Q M mass g hg e he
  have hν := (congrArg (fun μ => μ.map Prod.snd) hJ).trans (exports_backward_graph_snd _ _ hmB hB)
  change (C.extLaw e).bind (C.stepForward e he) = _
  rw [← hν]
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply measurable_snd hs,
    Measure.bind_apply (measurable_snd hs) hmF.aemeasurable]
  apply lintegral_congr
  intro x
  exact (Measure.map_apply measurable_prodMk_left (measurable_snd hs)).symm

/-- All forward laws have mass one and the later level as their
marginal after averaging over the earlier level. -/
public theorem exports_forwardLaw_marginal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    Measurable (C.forwardLaw e d he) ∧
      (∀ φ, IsProbabilityMeasure (C.forwardLaw e d he φ)) ∧
      (C.extLaw e).bind (C.forwardLaw e d he) = C.extLaw (e + d) := by
  let C := depthChain b Q M mass g
  dsimp only
  induction d with
  | zero =>
    exact ⟨Measure.measurable_dirac, fun x => by change IsProbabilityMeasure (Measure.dirac x); infer_instance, Measure.bind_dirac⟩
  | succ d ih =>
    have hd : e + d ≤ M := by omega
    obtain ⟨hml, hpl, hbl⟩ := ih (by omega)
    obtain ⟨hms, hbs⟩ := exports_forward_step_marginal hD hCons b Q M mass g hg (e + d) hd
    refine ⟨(Measure.measurable_bind' hms).comp hml, ?_, ?_⟩
    · intro φ
      have := hpl φ
      exact isProbabilityMeasure_bind hms.aemeasurable
        (ae_of_all _ (exports_stepForward_probability C (e + d) hd))
    · change (C.extLaw e).bind (fun x => (C.forwardLaw e d (by change e + d ≤ M + 1; omega) x).bind
        (C.stepForward (e + d) hd)) = C.extLaw (e + d + 1)
      rw [← Measure.bind_bind hml.aemeasurable, hbl, hbs]
      exact hms.aemeasurable

/-- Contraction of the forward conditional expectations of Step 6. -/
public theorem exports_condExpDown_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide (e + d)) → ℂ), MemLp f 2 (C.extLaw (e + d)) →
      MemLp (C.condExpDown e d he f) 2 (C.extLaw e) ∧
        sqNorm (C.extLaw e) (C.condExpDown e d he f) ≤ sqNorm (C.extLaw (e + d)) f := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f hf
  obtain ⟨hm, hp, hb⟩ := exports_forwardLaw_marginal hD hCons b Q M mass g hg e d he
  obtain ⟨hm', hsq⟩ := exports_kernel_contraction _ _ hm (fun x => (hp x).measure_univ.le) _ (hb.symm ▸ hf)
  rw [hb] at hsq
  exact ⟨hm', hsq⟩

private theorem exports_condExpDown_succ_comp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d + 1 ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ v : TorusField (C.extSide (e + d + 1)) → ℂ, MemLp v 2 (C.extLaw (e + d + 1)) →
      C.condExpDown e (d + 1) he v =ᵐ[C.extLaw e]
        C.condExpDown e d (by change e + d ≤ M + 1; omega)
          (fun y => ∫ z, v z ∂C.stepForward (e + d) (by change e + d ≤ M; omega) y) := by
  let C := depthChain b Q M mass g
  dsimp only
  intro v hv
  obtain ⟨hmF, _, hbF⟩ := exports_forwardLaw_marginal hD hCons b Q M mass g hg e (d + 1) he
  obtain ⟨_, hp, _⟩ := exports_forwardLaw_marginal hD hCons b Q M mass g hg e d (by omega)
  obtain ⟨hstep, _⟩ := exports_forward_step_marginal hD hCons b Q M mass g hg (e + d) (by omega)
  let k : Kernel (TorusField (C.extSide e)) (TorusField (C.extSide (e + d + 1))) :=
    ⟨C.forwardLaw e (d + 1) he, hmF⟩
  have _hk : IsMarkovKernel k := ⟨(exports_forwardLaw_marginal hD hCons b Q M mass g hg e (d + 1) he).2.1⟩
  have _hν := exports_level_probability hD b Q M mass g hg (e + d + 1) he
  have hI : Integrable v (k ∘ₘ C.extLaw e) := by
    change Integrable v ((C.extLaw e).bind (C.forwardLaw e (d + 1) he))
    rw [hbF]
    exact hv.integrable (by norm_num)
  filter_upwards [Measure.ae_integrable_of_integrable_comp hI] with x hx
  have := hp x
  exact exports_integral_probability_bind _ _ hstep (exports_stepForward_probability C (e + d) (by change e + d ≤ M; omega)) v hx

/-- Forward and backward expectations are adjoint across an arbitrary
number of observations, with the actual iterated laws. -/
public theorem exports_chain_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide e) → ℂ) (v : TorusField (C.extSide (e + d)) → ℂ),
      MemLp f 2 (C.extLaw e) → MemLp v 2 (C.extLaw (e + d)) →
      (∫ x, conj (f x) * C.condExpDown e d he v x ∂C.extLaw e) =
        ∫ y, conj (C.condExpUp e d he f y) * v y ∂C.extLaw (e + d) := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f v hf hv
  induction d with
  | zero => simp [ObservationChain.condExpDown, ObservationChain.condExpUp, ObservationChain.forwardLaw]
  | succ d ih =>
    have hd : e + d ≤ M := by omega
    let V (y : TorusField (C.extSide (e + d))) := ∫ z, v z ∂C.stepForward (e + d) hd y
    have hV : MemLp V 2 (C.extLaw (e + d)) := by
      obtain ⟨hm, hb⟩ := exports_forward_step_marginal hD hCons b Q M mass g hg (e + d) hd
      exact (exports_kernel_contraction _ _ hm
        (fun x => (exports_stepForward_probability C (e + d) hd x).measure_univ.le) _ (hb.symm ▸ hv)).1
    calc
      _ = ∫ x, conj (f x) * C.condExpDown e d (by change e + d ≤ M + 1; omega) V x ∂C.extLaw e :=
        integral_congr_ae ((exports_condExpDown_succ_comp hD hCons b Q M mass g hg e d he v hv).mono
          fun x hx => congrArg (conj (f x) * ·) hx)
      _ = ∫ y, conj (C.condExpUp e d (by change e + d ≤ M + 1; omega) f y) * V y ∂C.extLaw (e + d) :=
        ih (by omega) V hV
      _ = _ := exports_one_step_pairing hD hCons b Q M mass g hg (e + d) hd
        (C.condExpUp e d (by change e + d ≤ M + 1; omega) f) v
        (exports_condExpUp_memLp hD hCons b Q M mass g hg e d (by omega) f hf).1 hv


end Phi44.Proofs

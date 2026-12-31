module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S1314.TwoGrad.KernelContraction
import Phi44.Proofs.S1314.TwoGrad.KernelDuality
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Conditional pairings and contractions on the observation chain

These are the backward (L²) bound in Step 1 and the one-step
conditional pairing identity used in Step 6.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem level_probability (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M + 1) :
    IsProbabilityMeasure ((depthChain b Q M mass g).extLaw e) := by
  obtain ⟨hspin, _, hlevel, _⟩ := hD b Q M mass g hg
  cases e with
  | zero => exact hspin.isProbabilityMeasure
  | succ j => exact (hlevel j (by omega)).isProbabilityMeasure

private theorem stepLaw_probability (hD : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M)
    (φ : TorusField ((depthChain b Q M mass g).extSide (e + 1))) :
    IsProbabilityMeasure ((depthChain b Q M mass g).stepLaw e he φ) := by
  let C := depthChain b Q M mass g
  obtain ⟨_, hspin, _, hstep⟩ := hD b Q M mass g hg
  cases e with
  | zero => exact (hspin φ).isProbabilityMeasure
  | succ j =>
    have hj : j < M := by omega
    have hEn : C.stepEnergy j hj = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq _ _ _ _ _ _ he]
      funext x
      have hh {n n' : ℕ} (h : n = n') (f : TorusField n → ℝ) (x : TorusField n') :
          f (castField h.symm x) = transportEnergy h f x := by subst n'; rfl
      exact hh _ _ _
    have hG := (stepDomain_iff_hasGibbsDensity _ _).mp (hstep j he)
    have hprob : IsProbabilityMeasure
        (conditionalLaw b (C.stepEnergy j hj) φ) := by
      rw [hEn]
      exact (hG φ).isProbabilityMeasure
    change IsProbabilityMeasure
      ((conditionalLaw b (C.stepEnergy j hj) φ).map (castField (C.side_step j hj).symm))
    apply (Measure.isProbabilityMeasure_map_iff ?_).mpr hprob
    have hm {n n' : ℕ} (h : n = n') : Measurable (castField h : TorusField n → TorusField n') := by
      subst n'; exact measurable_id
    exact (hm _).aemeasurable

private theorem stepForward_probability (C : ObservationChain) (e : ℕ) (he : e ≤ C.M)
    (x : TorusField (C.extSide e)) : IsProbabilityMeasure (C.stepForward e he x) := by
  unfold ObservationChain.stepForward
  infer_instance

/-- Pairing duality across two successive observations. -/
public theorem one_step_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide e) → ℂ) (v : TorusField (C.extSide (e + 1)) → ℂ),
      MemLp f 2 (C.extLaw e) → MemLp v 2 (C.extLaw (e + 1)) →
      (∫ x, conj (f x) * (∫ y, v y ∂C.stepForward e he x) ∂C.extLaw e) =
        ∫ y, conj (∫ x, f x ∂C.stepLaw e he y) * v y ∂C.extLaw (e + 1) := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f v hf hv
  have _hμ := level_probability hD b Q M mass g hg e (by omega)
  have _hν := level_probability hD b Q M mass g hg (e + 1) (by omega)
  obtain ⟨hmF, hmB⟩ := measurable_step_joint_kernels b Q M mass g e he
  let J := (C.extLaw e).bind (fun x => (C.stepForward e he x).map fun y => (x, y))
  have hJ : J = (C.extLaw (e + 1)).bind (fun y => (C.stepLaw e he y).map fun x => (x, y)) :=
    hCons b Q M mass g hg e he
  have hF := stepForward_probability C e he
  have hB := stepLaw_probability hD b Q M mass g hg e he
  have hfst : J.map Prod.fst = C.extLaw e := forward_graph_fst _ _ hmF hF
  have hsnd : J.map Prod.snd = C.extLaw (e + 1) :=
    (congrArg (fun μ => μ.map Prod.snd) hJ).trans (backward_graph_snd _ _ hmB hB)
  exact joint_pairing _ _ J _ _ hmF hmB hF hB rfl hJ hfst hsnd f v hf hv

/-- The recursive backward conditional expectation is (L²)-contractive. -/
public theorem condExpUp_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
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
    obtain ⟨hm, hb⟩ := backward_step_marginal hCons b Q M mass g hg (e + d) hd
    obtain ⟨ihp, ihb⟩ := ih (by omega)
    have hm' : MemLp (C.condExpUp e d (by change e + d ≤ M + 1; omega) f) 2
        ((C.extLaw (e + d + 1)).bind (C.stepLaw (e + d) hd)) := hb.symm ▸ ihp
    have hmass (φ) : C.stepLaw (e + d) hd φ Set.univ ≤ 1 :=
      (stepLaw_probability hD b Q M mass g hg (e + d) hd φ).measure_univ.le
    obtain ⟨hp, hn⟩ := kernel_contraction _ _ hm hmass _ hm'
    refine ⟨hp, ?_⟩
    exact hn.trans (hb.symm ▸ ihb)


private theorem forward_step_marginal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    Measurable (C.stepForward e he) ∧ (C.extLaw e).bind (C.stepForward e he) = C.extLaw (e + 1) := by
  let C := depthChain b Q M mass g
  obtain ⟨hmF, hmB⟩ := measurable_step_joint_kernels b Q M mass g e he
  have hm : Measurable (C.stepForward e he) := by
    have hh := (Measure.measurable_map _ measurable_snd).comp hmF
    convert hh using 1
    funext x
    simp only [Function.comp_apply]
    rw [Measure.map_map measurable_snd measurable_prodMk_left]
    exact (Measure.map_id).symm
  refine ⟨hm, ?_⟩
  have hJ := hCons b Q M mass g hg e he
  have hB := stepLaw_probability hD b Q M mass g hg e he
  have hν := (congrArg (fun μ => μ.map Prod.snd) hJ).trans (backward_graph_snd _ _ hmB hB)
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
public theorem forwardLaw_marginal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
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
    obtain ⟨hms, hbs⟩ := forward_step_marginal hD hCons b Q M mass g hg (e + d) hd
    refine ⟨(Measure.measurable_bind' hms).comp hml, ?_, ?_⟩
    · intro φ
      have := hpl φ
      exact isProbabilityMeasure_bind hms.aemeasurable
        (ae_of_all _ (stepForward_probability C (e + d) hd))
    · change (C.extLaw e).bind (fun x => (C.forwardLaw e d (by change e + d ≤ M + 1; omega) x).bind
        (C.stepForward (e + d) hd)) = C.extLaw (e + d + 1)
      rw [← Measure.bind_bind hml.aemeasurable, hbl, hbs]
      exact hms.aemeasurable

/-- Contraction of the forward conditional expectations of Step 6. -/
public theorem condExpDown_memLp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    ∀ (f : TorusField (C.extSide (e + d)) → ℂ), MemLp f 2 (C.extLaw (e + d)) →
      MemLp (C.condExpDown e d he f) 2 (C.extLaw e) ∧
        sqNorm (C.extLaw e) (C.condExpDown e d he f) ≤ sqNorm (C.extLaw (e + d)) f := by
  let C := depthChain b Q M mass g
  dsimp only
  intro f hf
  obtain ⟨hm, hp, hb⟩ := forwardLaw_marginal hD hCons b Q M mass g hg e d he
  obtain ⟨hm', hsq⟩ := kernel_contraction _ _ hm (fun x => (hp x).measure_univ.le) _ (hb.symm ▸ hf)
  rw [hb] at hsq
  exact ⟨hm', hsq⟩

private theorem condExpDown_succ_comp (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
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
  obtain ⟨hmF, _, hbF⟩ := forwardLaw_marginal hD hCons b Q M mass g hg e (d + 1) he
  obtain ⟨_, hp, _⟩ := forwardLaw_marginal hD hCons b Q M mass g hg e d (by omega)
  obtain ⟨hstep, _⟩ := forward_step_marginal hD hCons b Q M mass g hg (e + d) (by omega)
  let k : Kernel (TorusField (C.extSide e)) (TorusField (C.extSide (e + d + 1))) :=
    ⟨C.forwardLaw e (d + 1) he, hmF⟩
  have _hk : IsMarkovKernel k := ⟨(forwardLaw_marginal hD hCons b Q M mass g hg e (d + 1) he).2.1⟩
  have _hν := level_probability hD b Q M mass g hg (e + d + 1) he
  have hI : Integrable v (k ∘ₘ C.extLaw e) := by
    change Integrable v ((C.extLaw e).bind (C.forwardLaw e (d + 1) he))
    rw [hbF]
    exact hv.integrable (by norm_num)
  filter_upwards [Measure.ae_integrable_of_integrable_comp hI] with x hx
  have := hp x
  exact integral_probability_bind _ _ hstep (stepForward_probability C (e + d) (by change e + d ≤ M; omega)) v hx

/-- Forward and backward expectations are adjoint across an arbitrary
number of observations, with the actual iterated laws. -/
public theorem chain_pairing (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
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
      obtain ⟨hm, hb⟩ := forward_step_marginal hD hCons b Q M mass g hg (e + d) hd
      exact (kernel_contraction _ _ hm
        (fun x => (stepForward_probability C (e + d) hd x).measure_univ.le) _ (hb.symm ▸ hv)).1
    calc
      _ = ∫ x, conj (f x) * C.condExpDown e d (by change e + d ≤ M + 1; omega) V x ∂C.extLaw e :=
        integral_congr_ae ((condExpDown_succ_comp hD hCons b Q M mass g hg e d he v hv).mono
          fun x hx => congrArg (conj (f x) * ·) hx)
      _ = ∫ y, conj (C.condExpUp e d (by change e + d ≤ M + 1; omega) f y) * V y ∂C.extLaw (e + d) :=
        ih (by omega) V hV
      _ = _ := one_step_pairing hD hCons b Q M mass g hg (e + d) hd
        (C.condExpUp e d (by change e + d ≤ M + 1; omega) f) v
        (condExpUp_memLp hD hCons b Q M mass g hg e d (by omega) f hf).1 hv


/-- The probability and marginal properties of the iterated posterior
used for the rare-event expectation and for the conditional variance. -/
public theorem backwardLaw_marginal (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    Measurable (C.stepLawUp e d he) ∧
      (∀ φ, IsProbabilityMeasure (C.stepLawUp e d he φ)) ∧
      (C.extLaw (e + d)).bind (C.stepLawUp e d he) = C.extLaw e := by
  let C := depthChain b Q M mass g
  dsimp only
  induction d with
  | zero =>
    exact ⟨Measure.measurable_dirac, fun x => by change IsProbabilityMeasure (Measure.dirac x); infer_instance, Measure.bind_dirac⟩
  | succ d ih =>
    have hd : e + d ≤ M := by omega
    obtain ⟨hml, hpl, hbl⟩ := ih (by omega)
    obtain ⟨hms, hbs⟩ := backward_step_marginal hCons b Q M mass g hg (e + d) hd
    refine ⟨(Measure.measurable_bind' hml).comp hms, ?_, ?_⟩
    · intro φ
      have := stepLaw_probability hD b Q M mass g hg (e + d) hd φ
      exact isProbabilityMeasure_bind hml.aemeasurable (ae_of_all _ hpl)
    · change (C.extLaw (e + d + 1)).bind (fun y => (C.stepLaw (e + d) hd y).bind
        (C.stepLawUp e d (by change e + d ≤ M + 1; omega))) = C.extLaw e
      rw [← Measure.bind_bind hms.aemeasurable, hbs, hbl]
      exact hml.aemeasurable

end Phi44.Proofs.TwoGrad

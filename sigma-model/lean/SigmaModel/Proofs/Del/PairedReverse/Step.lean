module

public import SigmaModel.Proofs.Del.PairedReverse.Tools
import SigmaModel.Proofs.Compact.LocalCentres.Decay
import Mathlib.Probability.Kernel.WithDensity

/-!
# Assembly of p.del.reverse
The joint draw of p.del.reverse at one step, from `HistoryNormalisation` and
`HistoryObservationKernel`.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelPairedReverse

theorem bind_map' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) {f : α → Measure β} (hf : Measurable f) {g : β → γ} (hg : Measurable g) :
    (μ.bind f).map g = μ.bind (fun a => (f a).map g) := by
  ext s hs
  rw [Measure.map_apply hg hs,Measure.bind_apply (hg hs) hf.aemeasurable,
    Measure.bind_apply (f := fun a => (f a).map g) hs
      ((Measure.measurable_map g hg).comp hf).aemeasurable]
  exact lintegral_congr fun a => (Measure.map_apply hg hs).symm

variable {g : Grid} [LinearOrder g.TestLabel]

structure StepFacts (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3) :
    Prop where
  undoM : Measurable (fun z : State g.X g.Y 3 × p.Collection => (Collection.undo z.2 z.1).1)
  prob : ∀ V ∈ chart D.tests.τ, IsProbabilityMeasure (DelJointDraw D p V)
  good : ∀ V ∈ chart D.tests.τ, Ecut D.tests.rate V < 8*D.tests.T →
    ∀ᵐ z ∂DelJointDraw D p V, (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2
  goodM : ∀ V, MeasurableSet {z : Config g.X 3 × p.Collection |
    (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2}
  meas : Measurable (fun V : (chart D.tests.τ : Set (Config g.Y 3)) => DelJointDraw D p V)
  rev : ∀ V ∈ chart D.tests.τ,
    (DelJointDraw D p V).map (fun z => (Collection.undo z.2 (z.1,V)).1) =
      (compactResidual D V).bind fun q => (p.weights ∅).reverse (q,V)
  loc : ∀ j, (p.rules j).Local

theorem weight_pos_iff (p : StepData g.X g.Y g.Y g.TestLabel 3) (r : State g.X g.Y 3)
    (γ : p.Collection) : 0 < p.weight ∅ r γ ↔ p.active ∅ r γ := by
  unfold StepData.weight
  constructor
  · intro h
    by_contra h0
    rw [ite_eq_right h0] at h
    exact lt_irrefl _ h
  · intro h
    rw [ite_eq_left h]
    refine mul_pos (Real.exp_pos _) (List.prod_pos ?_)
    intro a ha
    obtain ⟨g',hg',rfl⟩ := List.mem_map.1 ha
    exact (h.2.2 g' hg').2

theorem stepFacts (hN : HistoryNormalisation.Stmt) (hO : HistoryObservationKernel.Stmt)
    (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {C : ℝ} {P : ℕ} {c₀ cPath θ : ℝ} {alloc : Allocation g}
    (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath)
    (hφ : IsBump D.φ) (hg : g.Legal) (hb : D.b = p.b) (hZ : p.Z ∅ = D.Z)
    (hcoarse : 3 ≤ g.coarse)
    (hcf : CutoffGuards (R := g.fine) (n := 3) D.tests)
    (hcc : CutoffGuards (R := g.coarse) (n := 3) D.tests)
    (hR : RuleProperties p C P c₀ cPath) (hS : RuleSmooth p C P)
    (hstep : ObservationStep g p D.φ D.tests D.incoming.U D.centres θ alloc)
    (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 2)
    (hsm : ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (D.centres V x : Amb 3)))
      (ambientChart (chart D.tests.τ))) : StepFacts D p := by
  obtain ⟨hfin,-,hw,hu,-,hpi⟩ := hN 3 le_rfl C P c₀ cPath hC hc hcP g.coarse hcoarse g.X g.Y
    g.TestLabel p hR hS ∅ MeasurableSet.empty
  obtain ⟨-,-,hker,-,hmeas,-,-,-⟩ := hO 3 le_rfl D.φ hφ D.tests C P c₀ cPath hC hc hcP g hg
    hcf hcc p hR hS D.incoming.U D.centres θ alloc hθ hθ' hstep hsm
  have hres : ∀ V, compactResidual D V =
      g.conditionalFine D.φ D.tests p.b D.incoming.U D.centres (p.Z ∅) V := by
    intro V; unfold compactResidual; rw [hb,hZ]
  have hchart : ∀ r : State g.X g.Y 3, r ∈ p.chart ↔ r.1 ∈ chart D.tests.τ := by
    intro r; rw [hstep.2.2.2.1]; rfl
  have hu' : Measurable (fun z : State g.X g.Y 3 × p.Collection =>
      (Collection.undo z.2 z.1).1) := hu
  -- the history law is a kernel
  have := hfin
  have hZm : Measurable (p.Z ∅) := by
    have h := hw.stronglyMeasurable.integral_prod_right' (ν := (p.weights ∅).reference)
    exact h.measurable
  let k : State g.X g.Y 3 → p.Collection → ℝ≥0∞ := fun r γ =>
    ENNReal.ofReal (p.weight ∅ r γ/p.Z ∅ r)
  have hk : Measurable (Function.uncurry k) :=
    (Measurable.div hw (hZm.comp measurable_fst)).ennreal_ofReal
  let K : Kernel (State g.X g.Y 3) p.Collection :=
    (Kernel.const _ (p.weights ∅).reference).withDensity k
  have hK : ∀ r, K r = p.π ∅ r := fun r => by
    change Kernel.withDensity _ _ r = _
    rw [Kernel.withDensity_apply _ hk,Kernel.const_apply]
    rfl
  have hπ : Measurable (p.π ∅) := by
    have h : p.π ∅ = fun r => K r := funext fun r => (hK r).symm
    rw [h]; exact K.measurable
  have : IsSFiniteKernel K := 
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hpair : ∀ V : Config g.Y 3, Measurable (fun q : Config g.X 3 =>
      (p.π ∅ (q,V)).map (fun γ => (q,γ))) := by
    intro V
    let K' : Kernel (Config g.X 3) p.Collection :=
      K.comap (fun q => (q,V)) (measurable_id.prodMk measurable_const)
    have h : (fun q : Config g.X 3 => (p.π ∅ (q,V)).map (fun γ => (q,γ))) =
        fun q => (Kernel.id ×ₖ K') q := by
      funext q
      rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
      simp only [K',Kernel.comap_apply,hK]
    rw [h]; exact Kernel.measurable _
  have hpair' : ∀ V : Config g.Y 3, Measurable (fun q : Config g.X 3 =>
      (p.weights ∅).joint (q,V)) := by
    intro V
    have h : (fun q : Config g.X 3 => (p.weights ∅).joint (q,V)) = fun q =>
        ((p.π ∅ (q,V)).map (fun γ => (q,γ))).map
          (fun z : Config g.X 3 × p.Collection => ((z.1,V),z.2)) := by
      funext q
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [h]
    exact (Measure.measurable_map _ (by fun_prop)).comp (hpair V)
  have hjoint : ∀ V, DelJointDraw D p V =
      (g.reverseJoint D.φ D.tests p.b D.incoming.U D.centres (p.weights ∅) V).map
        (fun z => (z.1.1,z.2)) := by
    intro V
    unfold Grid.reverseJoint
    rw [bind_map' _ (hpair' V) (by fun_prop)]
    unfold DelJointDraw
    rw [hres]
    congr 1
    funext q
    unfold HistoryWeights.joint
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hprob : ∀ V ∈ chart D.tests.τ, IsProbabilityMeasure (DelJointDraw D p V) := by
    intro V hV
    rw [hjoint]
    have := (hker V hV).2.2.1
    infer_instance
  have hgoodM : ∀ V, MeasurableSet {z : Config g.X 3 × p.Collection |
      (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2} := by
    intro V
    refine MeasurableSet.inter ((measurable_fst.prodMk measurable_const) hR.domains.2.2.1) ?_
    have h : {z : Config g.X 3 × p.Collection | p.active ∅ (z.1,V) z.2} =
        (fun z => p.weight ∅ (z.1,V) z.2) ⁻¹' Set.Ioi 0 := by
      ext z; exact (weight_pos_iff p _ _).symm
    change MeasurableSet {z : Config g.X 3 × p.Collection | p.active ∅ (z.1,V) z.2}
    rw [h]
    have hm : Measurable (fun z : Config g.X 3 × p.Collection => p.weight ∅ (z.1,V) z.2) :=
      hw.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact hm measurableSet_Ioi
  refine ⟨hu',hprob,?_,hgoodM,?_,?_,hR.locality⟩
  · intro V hV hE
    have hout : ∀ᵐ q ∂compactResidual D V, q ∈ chart D.tests.τ ∧ (q,V) ∈ p.output := by
      rw [hres,Grid.conditionalFine]
      have hch : MeasurableSet (chart D.tests.τ : Set (Config g.X 3)) :=
        (CompactLocalCentres.isOpen_chart _).measurableSet
      have h1 : ∀ᵐ q ∂((productUnif g.X 3).restrict (chart D.tests.τ)).withDensity (fun q =>
          ENNReal.ofReal (g.regularIntegrand D.φ D.tests p.b D.incoming.U D.centres (p.Z ∅) q V /
            g.regularFactor D.φ D.tests p.b D.incoming.U D.centres (p.Z ∅) V)),
          q ∈ chart D.tests.τ :=
        (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hch)
      have hN : MeasurableSet {q : Config g.X 3 | (q,V) ∉ p.output} :=
        ((measurable_id.prodMk measurable_const) hR.domains.2.2.1).compl
      refine h1.and ?_
      rw [ae_iff,withDensity_apply _ hN]
      refine setLIntegral_eq_zero hN fun q hq => ?_
      have hq' : ∃ x, 2*D.tests.σ < residualChord q (D.centres V) x := by
        by_contra h
        push Not at h
        apply hq
        rw [hstep.2.2.2.2.2.1]
        exact ⟨hE,h⟩
      obtain ⟨x,hx⟩ := hq'
      have hσ : 0 < D.tests.σ := hcf.1.2.2.2.2.2.2.2.2.2.2.1
      have h0 : D.tests.ξ (residualChord q (D.centres V) x) = 0 := by
        unfold Tests.ξ
        rw [ite_eq_right]
        nlinarith
      have h2 : g.regularIntegrand D.φ D.tests p.b D.incoming.U D.centres (p.Z ∅) q V = 0 := by
        unfold Grid.regularIntegrand
        rw [Finset.prod_eq_zero (Finset.mem_univ x) h0,mul_zero]
      simp [h2]
    rw [ae_iff]
    have hc := (hgoodM V).compl
    change DelJointDraw D p V ({z : Config g.X 3 × p.Collection |
      (z.1,V) ∈ p.output ∧ p.active ∅ (z.1,V) z.2}ᶜ) = 0
    unfold DelJointDraw
    rw [Measure.bind_apply hc (hpair V).aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hout] with q hq
    rw [Pi.zero_apply,Measure.map_apply (by fun_prop) hc]
    have h := (hpi (q,V) ((hchart _).2 hq.1)).2.2.2
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    intro γ hγ hγ'
    exact hγ ⟨hq.2,hγ'⟩
  · have h : Measurable (fun V : (chart D.tests.τ : Set (Config g.Y 3)) =>
        g.reverseJoint D.φ D.tests p.b D.incoming.U D.centres (p.weights ∅) V) :=
      Measure.measurable_of_measurable_coe _ hmeas
    simp_rw [hjoint]
    exact (Measure.measurable_map _ (by fun_prop)).comp h
  · intro V hV
    unfold DelJointDraw
    have hm : Measurable (fun z : Config g.X 3 × p.Collection =>
        (Collection.undo z.2 (z.1,V)).1) :=
      hu'.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [bind_map' _ (hpair V) hm]
    congr 1
    funext q
    rw [Measure.map_map hm (by fun_prop)]
    rfl

end SigmaModel.DelPairedReverse

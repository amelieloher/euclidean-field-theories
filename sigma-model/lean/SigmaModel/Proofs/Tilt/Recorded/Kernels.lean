module

public import SigmaModel.Defs.Tilt.Replay
public import SigmaModel.Defs.Hist.Hypotheses
import Mathlib.Probability.Kernel.WithDensity
import SigmaModel.Proofs.Hist.JointLaw.Main
import SigmaModel.Proofs.Hist.ObservationKernel.Tools
import SigmaModel.Proofs.Hist.Normalisation.Proof
import SigmaModel.Proofs.Hist.RunLaw.Proof
import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
import SigmaModel.Proofs.Tilt.Recorded.WordMass

/-!
# The record kernels of one history step on a grid, for `TiltRecordedReference`
(P2:L5534–5538, L5554–5563)

`ae_reverseJoint_fibre`: the reverse joint law keeps the coarse field. `exists_forward_kernel`:
the finished forward draw is a Markov kernel on the fine fields, and the joint law of the step is
its composition with the law of the fine field.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

/-- The reverse joint law keeps the coarse field. -/
theorem ae_reverseJoint_fibre {g : Grid} {n : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (h : HistoryWeights (State g.X g.Y n) Γ (Config g.X n)) [SFinite h.reference]
    (hw : Measurable (Function.uncurry h.weight)) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n) (V : Config g.Y n) :
    ∀ᵐ z ∂g.reverseJoint φ t b U S h V, z.1.2 = V := by
  have hm : MeasurableSet {z : State g.X g.Y n × Γ | z.1.2 = V} :=
    measurableSet_eq_fun measurable_fst.snd measurable_const
  have hj : Measurable fun q : Config g.X n => h.joint (q,V) := by
    have h' := Measurable.comp (HistoryObservationKernel.measurable_joint h hw)
      (measurable_prodMk_right (y := V))
    exact h'
  unfold Grid.reverseJoint
  rw [ae_iff]
  change (Measure.bind _ _) {z : State g.X g.Y n × Γ | z.1.2 = V}ᶜ = 0
  rw [Measure.bind_apply hm.compl hj.aemeasurable]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun q => ?_)
  have hpm : Measurable fun γ : Γ => (((q,V),γ) : State g.X g.Y n × Γ) :=
    measurable_const.prodMk measurable_id
  change ((h.law (q,V)).map (fun γ => ((q,V),γ))) {z : State g.X g.Y n × Γ | z.1.2 = V}ᶜ = 0
  rw [Measure.map_apply hpm hm.compl]
  convert measure_empty (μ := h.law (q,V))
  ext γ
  exact iff_of_false (fun h => h rfl) (fun h => h)

theorem exists_forward_kernel {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
    {d : StepData g.X g.Y g.Y g.TestLabel n} {C c₀ cPath : ℝ} {P : ℕ} {φ : ℝ → ℝ} {t : Tests}
    (hn : 3 ≤ n) (hg : 3 ≤ g.coarse) (hd : RuleProperties d C P c₀ cPath) (hsm : RuleSmooth d C P)
    (T : Set (Config g.X n)) (hT : MeasurableSet T)
    (N : Kernel (Config g.X n) (Config g.Y n)) [IsMarkovKernel N]
    (hN : ∀ v ∈ T, N v = g.noiseLaw φ t d.b v)
    (hsup : ∀ v ∈ T, ∀ᵐ w ∂N v, (v,w) ∈ d.inputSupport)
    (μ : Measure (Config g.X n)) [SFinite μ] (hμ : ∀ᵐ v ∂μ, v ∈ T) (hin : d.input = μ ⊗ₘ N) :
    ∃ Q : Kernel (Config g.X n) (State g.X g.Y n × d.Collection), IsMarkovKernel Q ∧
      (∀ v ∈ T, Q v = (forwardDraw d φ t v).map (fun z => z.2.finish (v,z.1))) ∧
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z)) = μ ⊗ₘ Q := by
  classical
  have : NeZero g.coarse := g.coarse_pos
  have : NeZero g.fine := g.fine_pos
  have hnorm := hd.normalized
  -- the word kernel
  let ρ : Measure d.Word := wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ}
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) :=
    ReplayAsm.sFinite_wordReference (d := d) hnorm
  have : SFinite ρ := by dsimp only [ρ]; infer_instance
  let f := fun (q : State g.X g.Y n) (h : d.Word) => ENNReal.ofReal (d.forwardDensity ∅ q h)
  have hf : Measurable (Function.uncurry f) :=
    ReplayAsm.measurable_forwardDensity (d := d) hnorm ∅
  let W : Kernel (State g.X g.Y n) d.Word := (Kernel.const _ ρ).withDensity f
  have : IsSFiniteKernel W :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top
  have hW : ∀ q, W q = wordDraw d q := fun q => by
    rw [show W q = ρ.withDensity (f q) from Kernel.withDensity_apply _ hf q]
    rfl
  have hfinish : Measurable fun p : State g.X g.Y n × d.Word => p.2.finish p.1 :=
    HistoryRunLaw.measurable_finish (d := d) hnorm
  let fin := fun p : Config g.X n × (Config g.Y n × d.Word) => p.2.2.finish (p.1, p.2.1)
  have hfin : Measurable fin :=
    hfinish.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  let Q₀ : Kernel (Config g.X n) (State g.X g.Y n × d.Collection) :=
    (Kernel.id ×ₖ (N ⊗ₖ W)).map fin
  have hQ₀ : ∀ v (s : State g.X g.Y n × d.Collection → ℝ≥0∞), Measurable s →
      ∫⁻ z, s z ∂Q₀ v = ∫⁻ w, ∫⁻ h, s (h.finish (v,w)) ∂wordDraw d (v,w) ∂N v := by
    intro v s hs
    have hsf : Measurable fun p => s (fin p) := hs.comp hfin
    have hsec : Measurable fun p : Config g.Y n × d.Word => s (fin (v,p)) :=
      hsf.comp measurable_prodMk_left
    change ∫⁻ z, s z ∂((Kernel.id ×ₖ (N ⊗ₖ W)).map fin) v = _
    rw [Kernel.map_apply _ hfin, lintegral_map hs hfin, Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod, lintegral_map hsf measurable_prodMk_left,
      Kernel.lintegral_compProd _ _ _ hsec]
    exact lintegral_congr fun w => by rw [hW]
  have hcoll : Nonempty (State g.X g.Y n × d.Collection) := by
    have : Nonempty (Sph n) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
    exact ⟨((fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _), fun _ => Sum.inl ())⟩
  obtain ⟨z0⟩ := hcoll
  let Q : Kernel (Config g.X n) (State g.X g.Y n × d.Collection) :=
    Kernel.piecewise (s := T) hT Q₀ (Kernel.const _ (Measure.dirac z0))
  have hQite : ∀ v, Q v = if v ∈ T then Q₀ v else Measure.dirac z0 := fun v =>
    Kernel.piecewise_apply v
  have hQ : ∀ v ∈ T, Q v = Q₀ v := fun v hv => by rw [hQite, ite_eq_left hv]
  have hmass : ∀ v ∈ T, IsProbabilityMeasure (Q₀ v) := by
    intro v hv
    have : IsProbabilityMeasure (N v) := inferInstance
    constructor
    have h := hQ₀ v (fun _ => 1) measurable_const
    rw [lintegral_one] at h
    rw [h]
    have h1 : ∀ᵐ w ∂N v, ∫⁻ _, (1 : ℝ≥0∞) ∂wordDraw d (v,w) = 1 := by
      filter_upwards [hsup v hv] with w hw
      have := isProbability_wordDraw (d := d) hn hg hd hsm hw
      rw [lintegral_one, measure_univ]
    rw [lintegral_congr_ae h1, lintegral_one, measure_univ]
  refine ⟨Q, ⟨fun v => ?_⟩, fun v hv => ?_, ?_⟩
  · by_cases hv : v ∈ T
    · rw [hQ v hv]
      exact hmass v hv
    · rw [hQite, ite_eq_right hv]
      infer_instance
  · rw [hQ v hv]
    have : IsProbabilityMeasure (N v) := inferInstance
    have : SFinite (g.noiseLaw φ t d.b v) := hN v hv ▸ inferInstance
    have hf2 : Measurable fun z : Config g.Y n × d.Word => z.2.finish (v,z.1) :=
      hfin.comp measurable_prodMk_left
    refine Measure.ext_of_lintegral _ fun s hs => ?_
    have hfd : Measurable fun z : Config g.Y n × d.Word =>
        ENNReal.ofReal (d.forwardDensity ∅ (v,z.1) z.2) :=
      ReplayAsm.measurable_density_section hnorm v
    have hsz : Measurable fun z : Config g.Y n × d.Word => s (z.2.finish (v,z.1)) :=
      hs.comp hf2
    rw [hQ₀ v s hs, lintegral_map hs hf2, hN v hv]
    change _ = ∫⁻ z, s (z.2.finish (v,z.1)) ∂((g.noiseLaw φ t d.b v).prod ρ).withDensity
      (fun z => ENNReal.ofReal (d.forwardDensity ∅ (v,z.1) z.2))
    rw [lintegral_withDensity_eq_lintegral_mul _ hfd hsz,
      lintegral_prod _ (hfd.mul hsz).aemeasurable]
    refine lintegral_congr fun w => ?_
    have h1 : Measurable fun h : d.Word => ENNReal.ofReal (d.forwardDensity ∅ (v,w) h) := by
      have h := Measurable.comp hfd (measurable_prodMk_left (x := w))
      exact h
    have h2 : Measurable fun h : d.Word => s (h.finish (v,w)) := by
      have h := Measurable.comp hsz (measurable_prodMk_left (x := w))
      exact h
    exact lintegral_withDensity_eq_lintegral_mul ρ h1 h2
  · have hnm := HistoryNormalisation.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
      hd.positive.2.2.2 g.coarse hg _ _ _ d hd hsm ∅ MeasurableSet.empty
    have hundo : Measurable fun z : State g.X g.Y n × d.Collection =>
        (d.weights ∅).undo z.1 z.2 := hnm.2.2.2.1
    have hjoint := (HistoryJointLaw.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
      hd.positive.2.2.2 g.coarse hg _ _ _ d hd hsm).1
    have hrun := HistoryRunLaw.proof n hn C P c₀ cPath hd.positive.1 hd.positive.2.2.1
      hd.positive.2.2.2 g.coarse hg _ _ _ d hd hsm ∅
    have hpair : Measurable fun z : State g.X g.Y n × d.Collection =>
        ((d.weights ∅).undo z.1 z.2, z) := hundo.prodMk measurable_id
    have hback : ∀ᵐ z ∂d.runLaw ∅,
        (d.weights ∅).undo (z.2.finish z.1).1 (z.2.finish z.1).2 = z.1.1 :=
      hrun.2.2.2.2.mono fun z hz => congrArg Prod.fst hz.2
    refine Measure.ext_of_lintegral _ fun s hs => ?_
    have hsv : Measurable fun q : State g.X g.Y n × d.Word => s (q.1.1, q.2.finish q.1) :=
      hs.comp (measurable_fst.fst.prodMk hfinish)
    have hsp : Measurable fun z => s ((d.weights ∅).undo z.1 z.2, z) := hs.comp hpair
    have hback' : ∀ᵐ q ∂d.runLaw ∅,
        s ((d.weights ∅).undo (q.2.finish q.1).1 (q.2.finish q.1).2, q.2.finish q.1) =
          s (q.1.1, q.2.finish q.1) := hback.mono fun z hz => by rw [hz]
    rw [lintegral_map hs hpair, ← hjoint, lintegral_map hsp hfinish, lintegral_congr_ae hback']
    have hfm : Measurable fun q : State g.X g.Y n × d.Word =>
        ENNReal.ofReal (d.forwardDensity ∅ q.1 q.2) := hf
    change ∫⁻ q, s (q.1.1, q.2.finish q.1) ∂(d.input.prod ρ).withDensity
      (fun q => ENNReal.ofReal (d.forwardDensity ∅ q.1 q.2)) = _
    have : SFinite d.input := by
      rw [hin]
      infer_instance
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm hsv,
      lintegral_prod _ (hfm.mul hsv).aemeasurable, Measure.lintegral_compProd hs]
    have hG : Measurable fun q : State g.X g.Y n => ∫⁻ h, s (q.1, h.finish q) ∂wordDraw d q := by
      have h := hsv.lintegral_kernel_prod_right' (κ := W)
      simpa only [hW] using h
    have hin' : ∀ q : State g.X g.Y n,
        ∫⁻ h, ((fun q : State g.X g.Y n × d.Word =>
          ENNReal.ofReal (d.forwardDensity ∅ q.1 q.2)) *
            fun q : State g.X g.Y n × d.Word => s (q.1.1, q.2.finish q.1)) (q,h) ∂ρ =
        ∫⁻ h, s (q.1, h.finish q) ∂wordDraw d q := by
      intro q
      have h1 : Measurable (f q) := by
        have h := Measurable.comp hf (measurable_prodMk_left (x := q))
        exact h
      have h2 : Measurable fun h : d.Word => s (q.1, h.finish q) := by
        have h := Measurable.comp hsv (measurable_prodMk_left (x := q))
        exact h
      exact (lintegral_withDensity_eq_lintegral_mul ρ h1 h2).symm
    refine (lintegral_congr hin').trans ?_
    rw [hin, Measure.lintegral_compProd hG]
    refine lintegral_congr_ae ?_
    filter_upwards [hμ] with v hv
    rw [hQ v hv, hQ₀ v (fun z => s (v,z)) (hs.comp measurable_prodMk_left)]

end SigmaModel.TiltRecordedReference

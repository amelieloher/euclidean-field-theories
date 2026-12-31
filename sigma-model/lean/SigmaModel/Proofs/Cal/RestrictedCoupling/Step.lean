module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.Coupling
public import SigmaModel.Proofs.Cal.RestrictedCoupling.Geometry
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# One transition with separated windows
For `CalRestrictedCoupling`, P2:L4780–4793. The unrestricted run of the simulator has the joint law
of the step, so the coupling of the restricted runs has the law of the input and the result of any
pair of random variables with that joint law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

/-- The input and the output of the unrestricted run of a simulator have the joint law of the
step, read backwards. -/
theorem simulator_jointLaw (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {G : Cal.Simulator d} (hG : G.Valid d) :
    (d.input.prod (Cal.seedLaw d)).map
        (fun z => (z.1.1, Cal.simOutput d G Finset.univ z.1 z.2)) =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, z.1)) := by
  have hrun := HistoryRunLaw.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs ∅
  have hjoint := HistoryJointLaw.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs
  have hnormal := HistoryNormalisation.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs ∅ MeasurableSet.empty
  have hfinish := hrun.2.2.2.1
  have hundo : Measurable (fun z : State X Y n × d.Collection =>
      ((d.weights ∅).undo z.1 z.2, z.1)) := hnormal.2.2.2.1.prodMk measurable_fst
  have hword : Measurable (fun z : State X Y n × d.Word =>
      (z.1.1, runState z.1 z.2.attempts)) :=
    measurable_fst.fst.prodMk hfinish.fst
  calc _ = (d.runLaw ∅).map (fun z => (z.1.1, runState z.1 z.2.attempts)) := by
        rw [Hist.StepData.runLaw, ← (hG Finset.univ).2.1,
          Measure.map_map hword (measurable_fst.prodMk (hG Finset.univ).1)]
        rfl
    _ = _ := by
        rw [← hjoint.1, Measure.map_map hundo hfinish]
        apply Measure.map_congr
        filter_upwards [hrun.2.2.2.2] with z hz
        change (z.1.1, runState z.1 z.2.attempts) =
          ((Collection.undo z.2.collection (runState z.1 z.2.attempts)).1,
            runState z.1 z.2.attempts)
        rw [hz.2]

/-- The coupling for one transition with separated windows, for any pair of random variables with
the joint law of the step. -/
theorem step_coupling (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) {ν : Y → Kernel (Config X n) (Sph n)} {supp : Set (Config X n)}
    (hN : Noise d ν supp) {out : State X Y n → Config (Site R R) n} (ho : Output d out)
    {G : Cal.Simulator d} (hG : G.Valid d) {radius m : ℕ} {c : ℝ}
    {A : Fin m → Finset (Site R R)} (hρ : 4 * ⌈logarithmic C P d.b⌉₊ ≤ radius)
    (hdisj : ∀ a b, a ≠ b → Disjoint (Compact.neighbourhood (A a) (3*radius))
      (Compact.neighbourhood (A b) (3*radius)))
    (hae : ∀ a, ∀ᵐ z ∂d.input.prod (Cal.seedLaw d),
      d.Agree (A a) (Cal.simOutput d G
          (Finset.univ.biUnion fun a => Cal.selectNear d (A a) radius) z.1 z.2)
        (Cal.simOutput d G (Cal.selectNear d (A a) radius) z.1 z.2))
    (hbound : ∀ I : Finset (Fin m), (d.input.prod (Cal.seedLaw d)).real
      (⋂ a ∈ I, {z | ¬ d.Agree (A a) (Cal.simOutput d G Finset.univ z.1 z.2)
        (Cal.simOutput d G (Finset.univ.biUnion fun a => Cal.selectNear d (A a) radius)
          z.1 z.2)}) ≤ Real.exp (-c*radius*I.card))
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (input : Ω → Config X n)
    (result : Ω → Config (Site R R) n) (hpair : AEMeasurable (fun z => (input z, result z)) Q)
    (hJ : Q.map (fun z => (input z, result z)) =
      d.jointLaw.map (fun z => ((d.weights ∅).undo z.1 z.2, out z.1))) :
    ∃ (κ : ∀ a : Fin m, Kernel (Config X n) (Config (A a) n))
      (μ : Measure ((Config X n × Config (Site R R) n) × (∀ a, Config (A a) n)))
      (K : Kernel (Config X n) (∀ a, Config (A a) n)),
      (∀ a, IsMarkovKernel (κ a)) ∧ IsMarkovKernel K ∧ IsProbabilityMeasure μ ∧
      μ.map Prod.fst = Q.map (fun z => (input z, result z)) ∧
      μ.map (fun z => (z.1.1, z.2)) = Q.map input ⊗ₘ K ∧
      (∀ v, K v = Measure.pi fun a => κ a v) ∧
      (∀ a q q', (∀ x, d.block x ∈ Compact.neighbourhood (A a) (2*radius) → q x = q' x) →
        κ a q = κ a q') ∧
      (∀ I : Finset (Fin m), μ.real
        (⋂ a ∈ I, {z | Cal.restrictField (A a) z.1.2 ≠ z.2 a}) ≤
        Real.exp (-c*radius*I.card)) ∧
      ∀ a, ∀ v ∈ supp, κ a v =
        (Cal.selectedOutput d (Cal.selectNear d (A a) radius) v).map
          fun r => Cal.restrictField (A a) (out r) := by
  have hsep : Separated d A (fun a => windowHull d (A a) radius)
      (fun a => Cal.selectNear d (A a) radius) := by
    refine ⟨fun a => Finset.subset_union_left, fun a j hj => ?_, fun a b hab => ?_⟩
    · exact Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem
        (fun j => (d.rules j).patch) hj)
    · have hsub : ∀ a, windowHull d (A a) radius ⊆
          Compact.neighbourhood (A a) (3*radius) := fun a =>
        (windowHull_subset h hρ).trans (near_mono (by omega))
      exact (hdisj a b hab).mono (hsub a) (hsub b)
  obtain ⟨κ, μ, K, hκ, hK, hμ, h1, h2, h3, h4, h5, h6⟩ :=
    coupling hn hR h hs hN ho hsep hG
      (Finset.univ.biUnion fun a => Cal.selectNear d (A a) radius)
      (b := -c*radius) hae hbound
  have hjoint := simulator_jointLaw hn hR h hs hG
  have hsim : Measurable (fun z : State X Y n × Cal.Seeds d =>
      (z.1.1, Cal.simOutput d G Finset.univ z.1 z.2)) :=
    measurable_fst.fst.prodMk
      ((measurable_endState hn hR h hs).comp (measurable_fst.prodMk (hG Finset.univ).1))
  have hmap : Measurable (Prod.map id out : Config X n × State X Y n →
      Config X n × Config (Site R R) n) := measurable_id.prodMap ho.measurable
  have hundo : Measurable (fun z : State X Y n × d.Collection =>
      ((d.weights ∅).undo z.1 z.2, z.1)) :=
    (HistoryNormalisation.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
      h.positive.2.2.2 R hR X Y J d h hs ∅ MeasurableSet.empty).2.2.2.1.prodMk measurable_fst
  have hfst : μ.map Prod.fst = Q.map (fun z => (input z, result z)) := by
    have e := congrArg (Measure.map (Prod.map id out)) hjoint
    rw [Measure.map_map hmap hsim, Measure.map_map hmap hundo] at e
    rw [h1, hJ]
    exact e
  have hin : Q.map input = d.input.map Prod.fst := by
    have e1 : Q.map input = (Q.map fun z => (input z, result z)).map Prod.fst := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpair]
      rfl
    have e2 : (μ.map (fun z => (z.1.1, z.2))).map Prod.fst = (μ.map Prod.fst).map Prod.fst := by
      have hW : Measurable (fun z : (Config X n × Config (Site R R) n) ×
          (∀ a, Config (A a) n) => (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
      rw [Measure.map_map measurable_fst hW, Measure.map_map measurable_fst measurable_fst]
      rfl
    have hSF : SFinite (d.input.map Prod.fst) := by
      rw [← Measure.fst]
      have : SFinite d.input := by
        have hrun := HistoryRestrictedRun.proof n hn C P c₀ cPath h.positive.1
          h.positive.2.2.1 h.positive.2.2.2 R hR X Y J d h hs ∅ ∅
        have := hrun.1
        rw [← hrun.2.1]
        infer_instance
      infer_instance
    rw [e1, ← hfst, ← e2, h2]
    exact Measure.fst_compProd _ _
  refine ⟨κ, μ, K, hκ, hK, hμ, hfst, ?_, h3, ?_, h5, h6⟩
  · rw [h2, hin]
  · intro a q q' hq
    exact h4 a q q' fun x hx => hq x (windowHull_subset h hρ hx)

end SigmaModel.CalRestrictedCoupling

module

public import SigmaModel.Proofs.Cal.RestrictedCoupling.Words
public import SigmaModel.Proofs.Hist.RunLaw.Proof
public import SigmaModel.Proofs.Hist.Reconstruction.RestrictedTheorem
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# The window kernel of a restricted selection
For `CalRestrictedCoupling`, P2:L4780–4793. The law of one window read after a restricted run from
a fixed state is a Markov kernel which reads the state only near the window, and it is the
conditional law of the window of the simulator given its input.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

open Compact Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

/-- The part of the output of a run which is read: the values on the sites of `A`. -/
@[expose] def readout (out : State X Y n → Config (Site R R) n) (A : Finset (Site R R))
    (p : State X Y n × d.Word) : Config A n :=
  Cal.restrictField A (out (runState p.1 p.2.attempts))

/-- The data of an output map: it is measurable and reads the state site by site. -/
structure Output (d : StepData X Y (Site R R) J n)
    (out : State X Y n → Config (Site R R) n) : Prop where
  measurable : Measurable out
  agree : ∀ (W : Finset (Site R R)) r r', d.Agree W r r' → ∀ x ∈ W, out r x = out r' x

variable {out : State X Y n → Config (Site R R) n}

theorem measurable_endState (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) :
    Measurable (fun p : State X Y n × d.Word => runState p.1 p.2.attempts) :=
  ((HistoryRunLaw.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1 h.positive.2.2.2 R hR
    X Y J d h hs ∅).2.2.2.1).fst

theorem measurable_readout (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) (ho : Output d out) (A : Finset (Site R R)) :
    Measurable (readout (d := d) out A) :=
  Measurable.of_eval fun x => (measurable_pi_apply x.val).comp
    (ho.measurable.comp (measurable_endState hn hR h hs))

omit [DecidableEq X] [DecidableEq Y] in
theorem sFinite_words (h : RuleProperties d C P c₀ cPath) (S : Finset J) :
    SFinite ((wordReference (rules := d.rules) (budget := d.budget)).restrict
      {g : d.Word | g.Valid ∧ g.1.1 = S}) := by
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    have : ∀ s : Shape J d.budget, ∀ i, IsProbabilityMeasure
        (markReference (rules := d.rules) s i) :=
      fun s => HistoryRestrictedRun.isProbabilityMeasure_mark h.normalized s
    infer_instance
  infer_instance

/-- The word law of the selection `S` as a kernel in the state. -/
noncomputable def wordKernel (h : RuleProperties d C P c₀ cPath) (S : Finset J) :
    Kernel (State X Y n) d.Word where
  toFun r := Cal.wordLaw d S r
  measurable' := by
    have := sFinite_words h S
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    unfold Cal.wordLaw
    simp_rw [withDensity_apply _ hs]
    exact (HistoryJointLaw.measurable_forwardDensity h).lintegral_prod_right'

omit [DecidableEq X] [DecidableEq Y] in
theorem wordKernel_apply (h : RuleProperties d C P c₀ cPath) (S : Finset J) (r : State X Y n) :
    wordKernel h S r = Cal.wordLaw d S r := (rfl)

omit [DecidableEq X] [DecidableEq Y] in
theorem isSFiniteKernel_wordKernel (h : RuleProperties d C P c₀ cPath) (S : Finset J) :
    IsSFiniteKernel (wordKernel h S) := by
  have := sFinite_words h S
  have e : wordKernel h S = Kernel.withDensity (Kernel.const _
      ((wordReference (rules := d.rules) (budget := d.budget)).restrict
        {g : d.Word | g.Valid ∧ g.1.1 = S}))
      (fun r g => ENNReal.ofReal (d.forwardDensity ∅ r g)) := by
    refine Kernel.ext fun r => ?_
    rw [Kernel.withDensity_apply _ (HistoryJointLaw.measurable_forwardDensity h),
      Kernel.const_apply]
    rfl
  rw [e]
  exact Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.ofReal_ne_top

/-- The window of the run from a fixed state, before normalization off the input support. -/
@[expose] noncomputable def rawWindow (d : StepData X Y (Site R R) J n)
    (out : State X Y n → Config (Site R R) n) (S : Finset J) (A : Finset (Site R R))
    (r : State X Y n) : Measure (Config A n) :=
  (Cal.wordLaw d S r).map (fun g => readout out A (r, g))

theorem measurable_rawWindow (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) (ho : Output d out) (S : Finset J) (A : Finset (Site R R)) :
    Measurable (rawWindow d out S A) := by
  have := isSFiniteKernel_wordKernel h S
  have hφ := measurable_readout hn hR h hs ho A
  have e : rawWindow d out S A =
      ((Kernel.id ×ₖ wordKernel h S).map (readout out A) :
        Kernel (State X Y n) (Config A n)) := by
    funext r
    rw [Kernel.map_apply _ hφ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hφ measurable_prodMk_left]
    rfl
  rw [e]
  exact Kernel.measurable _

open scoped Classical in
/-- The window kernel: the law of the window where it has mass one, and the unchanged window
elsewhere. -/
noncomputable def windowKernel (hn : 3 ≤ n) (hR : 3 ≤ R) (h : RuleProperties d C P c₀ cPath)
    (hs : RuleSmooth d C P) (ho : Output d out) (S : Finset J) (A : Finset (Site R R)) :
    Kernel (State X Y n) (Config A n) where
  toFun r := if rawWindow d out S A r Set.univ = 1 then rawWindow d out S A r
    else Measure.dirac (Cal.restrictField A (out r))
  measurable' := by
    refine Measurable.ite ?_ (measurable_rawWindow hn hR h hs ho S A) ?_
    · exact (Measure.measurable_coe MeasurableSet.univ).comp
        (measurable_rawWindow hn hR h hs ho S A) (measurableSet_singleton 1)
    · exact Measure.measurable_dirac.comp
        (Measurable.of_eval fun x => (measurable_pi_apply x.val).comp ho.measurable)

variable {hn : 3 ≤ n} {hR : 3 ≤ R} {h : RuleProperties d C P c₀ cPath}
  {hs : RuleSmooth d C P} {ho : Output d out} {S : Finset J} {A : Finset (Site R R)}

instance : IsMarkovKernel (windowKernel hn hR h hs ho S A) := by
  refine ⟨fun r => ⟨?_⟩⟩
  change (if rawWindow d out S A r Set.univ = 1 then rawWindow d out S A r
    else Measure.dirac (Cal.restrictField A (out r))) Set.univ = 1
  split
  · assumption
  · exact measure_univ

theorem windowKernel_of_mem {r : State X Y n} (hr : r ∈ d.inputSupport) :
    windowKernel hn hR h hs ho S A r = rawWindow d out S A r := by
  have hm : rawWindow d out S A r Set.univ = 1 := by
    have hm' : Measurable (fun g => readout (d := d) out A (r, g)) :=
      (measurable_readout hn hR h hs ho A).comp measurable_prodMk_left
    unfold rawWindow
    rw [Measure.map_apply hm' MeasurableSet.univ, Set.preimage_univ, wordLaw_univ h hr]
  exact ite_eq_left hm

/-- The window kernel reads the state only on a set which contains the window and the patches of
the selection. -/
theorem windowKernel_congr {W : Finset (Site R R)} (hA : A ⊆ W)
    (hS : ∀ j ∈ S, (d.rules j).patch ⊆ W) {r r' : State X Y n} (hr : d.Agree W r r') :
    windowKernel hn hR h hs ho S A r = windowKernel hn hR h hs ho S A r' := by
  have hpatch : ∀ g : d.Word, g.Valid ∧ g.1.1 = S → ∀ a ∈ g.attempts,
      (d.rules a.1).patch ⊆ W := by
    intro g hg a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hS _ (hg.2 ▸ attempt_label_mem hg.1 i)
  have hae : ∀ᵐ g ∂Cal.wordLaw d S r, g.Valid ∧ g.1.1 = S :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (HistoryRestrictedRun.measurableSet_valid (d := d) S))
  have hlaw : Cal.wordLaw d S r = Cal.wordLaw d S r' := by
    unfold Cal.wordLaw
    refine withDensity_congr_ae ?_
    refine (ae_restrict_mem (HistoryRestrictedRun.measurableSet_valid (d := d) S)).mono
      fun g hg => ?_
    exact congrArg ENNReal.ofReal
      (forwardDensity_congr h.locality (hpatch g hg) hr)
  have hraw : rawWindow d out S A r = rawWindow d out S A r' := by
    unfold rawWindow
    rw [← hlaw]
    refine Measure.map_congr (hae.mono fun g hg => ?_)
    funext x
    exact ho.agree W _ _ (agree_runState h.locality _ (hpatch g hg) hr) _ (hA x.2)
  have hbase : Cal.restrictField A (out r) = Cal.restrictField A (out r') :=
    funext fun x => ho.agree W _ _ hr _ (hA x.2)
  change (if rawWindow d out S A r Set.univ = 1 then rawWindow d out S A r
      else Measure.dirac (Cal.restrictField A (out r))) =
    (if rawWindow d out S A r' Set.univ = 1 then rawWindow d out S A r'
      else Measure.dirac (Cal.restrictField A (out r')))
  rw [hraw, hbase]

/-- Given the input, the window of the simulator has the law of the window kernel. -/
theorem map_seed_eq_windowKernel {G : Cal.Simulator d} (hG : G.Valid d) :
    ∀ᵐ r ∂d.input,
      (Cal.seedLaw d).map (fun u => readout out A (r, G S (r, u))) =
        windowKernel hn hR h hs ho S A r := by
  have hrun := HistoryRestrictedRun.proof n hn C P c₀ cPath h.positive.1 h.positive.2.2.1
    h.positive.2.2.2 R hR X Y J d h hs S ∅
  have : IsProbabilityMeasure d.input := by
    have := hrun.1
    rw [← hrun.2.1]
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have : IsProbabilityMeasure (Cal.seedLaw d) := by
    have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (h.normalized j).1
    unfold Cal.seedLaw
    infer_instance
  have := isSFiniteKernel_wordKernel h S
  have hφ := measurable_readout hn hR h hs ho A
  have hGm := (hG S).1
  let κ : Kernel (State X Y n) (Config A n) :=
    (Kernel.id ×ₖ Kernel.const (State X Y n) (Cal.seedLaw d)).map
      (fun z => readout out A (z.1, G S z))
  have hm : Measurable (fun z : State X Y n × Cal.Seeds d => readout out A (z.1, G S z)) :=
    hφ.comp (measurable_fst.prodMk hGm)
  have hκ : ∀ r, κ r = (Cal.seedLaw d).map (fun u => readout out A (r, G S (r, u))) := by
    intro r
    rw [Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
    rfl
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hm
  have hcomp : d.input ⊗ₘ κ = d.input ⊗ₘ windowKernel hn hR h hs ho S A := by
    have hpair : Measurable (fun p : State X Y n × d.Word => (p.1, readout out A p)) :=
      measurable_fst.prodMk hφ
    have hlaw : d.input ⊗ₘ wordKernel h S = d.restrictedRunLaw S ∅ := by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [Measure.lintegral_compProd hf,
        HistoryRestrictedRun.lintegral_restricted h (by omega) S ∅ hf]
      refine lintegral_congr fun r => ?_
      change ∫⁻ g, f (r, g) ∂Cal.wordLaw d S r = _
      unfold Cal.wordLaw HistoryRestrictedRun.term
      exact lintegral_withDensity_eq_lintegral_mul _
        ((HistoryJointLaw.measurable_forwardDensity h).comp measurable_prodMk_left)
        (hf.comp measurable_prodMk_left)
    have h1 : d.input ⊗ₘ κ =
        (d.restrictedRunLaw S ∅).map (fun p => (p.1, readout out A p)) := by
      rw [← (hG S).2.1, Measure.map_map hpair (measurable_fst.prodMk hGm)]
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      have hz : Measurable (fun z : State X Y n × Cal.Seeds d =>
          (z.1, readout out A (z.1, G S z))) := measurable_fst.prodMk hm
      change _ = ∫⁻ w, f w ∂(d.input.prod (Cal.seedLaw d)).map
        (fun z => (z.1, readout out A (z.1, G S z)))
      rw [Measure.lintegral_compProd hf, lintegral_map hf hz,
        lintegral_prod (fun z => f (z.1, readout out A (z.1, G S z))) (hf.comp hz).aemeasurable]
      refine lintegral_congr fun r => ?_
      rw [hκ r]
      exact lintegral_map (f := fun w => f (r, w)) (hf.comp measurable_prodMk_left)
        (hm.comp measurable_prodMk_left)
    have h2 : d.input ⊗ₘ windowKernel hn hR h hs ho S A =
        (d.input ⊗ₘ wordKernel h S).map (fun p => (p.1, readout out A p)) := by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [Measure.lintegral_compProd hf, lintegral_map hf hpair,
        Measure.lintegral_compProd (f := fun p => f (p.1, readout out A p)) (hf.comp hpair)]
      refine lintegral_congr_ae ((HistoryRestrictedRun.ae_input h).mono fun r hr => ?_)
      change ∫⁻ w, f (r, w) ∂windowKernel hn hR h hs ho S A r =
        ∫⁻ g, f (r, readout out A (r, g)) ∂Cal.wordLaw d S r
      rw [windowKernel_of_mem hr]
      exact lintegral_map (f := fun w => f (r, w)) (hf.comp measurable_prodMk_left)
        (hφ.comp measurable_prodMk_left)
    rw [h1, h2, hlaw]
  filter_upwards [Kernel.ae_eq_of_compProd_eq hcomp] with r hr
  rw [← hκ r, hr]

end SigmaModel.CalRestrictedCoupling

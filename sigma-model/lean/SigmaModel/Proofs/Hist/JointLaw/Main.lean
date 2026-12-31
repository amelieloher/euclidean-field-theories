module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.JointLaw.Identity
public import SigmaModel.Proofs.Hist.JointLaw.Pointwise
public import SigmaModel.Proofs.Hist.RunLaw.Proof
public import SigmaModel.Proofs.Hist.Interleaving.Main
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.Reconstruction.SupportedTheorem
public import SigmaModel.Proofs.Hist.Omission.Measurable

/-!
# p.cpt.history/joint: `HistoryJointLaw` (P2:L1804–1808, L1839–1864)

The law of the marked runs, pushed to the output state and the retained collection, has the
displayed density.  A run is undone by the change of variables of its attempts, its density
factorises over the histories, and the sum over the runs is the reference integral over the
collections.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.HistoryJointLaw

open SigmaModel.Hist SigmaModel.Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath : ℝ} {P : ℕ}

/-- A composition with the argument written out.  Unlike `Measurable.comp` it asks the
elaborator to unfold nothing when the functions are definitions. -/
private lemma measurable_app {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {G : β → γ} {f : α → β} (hG : Measurable G) (hf : Measurable f) :
    Measurable fun x => G (f x) :=
  hG.comp hf

/-- What the joint law takes from the other history statements. -/
structure JointInputs (d : StepData X Y (Site R R) J n) : Prop where
  run_ae : ∀ᵐ z ∂d.runLaw ∅, Collection.Valid d.cap z.2.collection ∧
    Collection.undo z.2.collection (runState z.1 z.2.attempts) = z.1
  area_prob : IsProbabilityMeasure d.area
  run_prob : IsProbabilityMeasure (d.runLaw ∅)
  run_fst : (d.runLaw ∅).map Prod.fst = d.input
  run_meas : Measurable fun z : State X Y n × d.Word => z.2.finish z.1
  inter : ∀ g : d.Word, g.Valid → g.1.1 = Finset.univ →
    ∀ r, Collection.undo g.collection (runState r g.attempts) = r
  support : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
    (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart
  recon : ∀ r ∈ d.output, ∀ γ : d.Collection, d.active ∅ r γ →
    ∃ g : d.Word, g.Valid ∧ g.1.1 = Finset.univ ∧ g.collection = γ
  ref_finite : IsFiniteMeasure (d.weights ∅).reference
  weight_meas : Measurable (Function.uncurry (d.weights ∅).weight)
  fibre : ∀ r ∈ d.chart, (∀ γ, 0 ≤ d.weight ∅ r γ) ∧
    Integrable (d.weight ∅ r) (d.weights ∅).reference ∧ 1 ≤ d.Z ∅ r

open Classical in
/-- The numerator of the density of the joint law. -/
def endDensity (d : StepData X Y (Site R R) J n) (r : State X Y n) (γ : d.Collection) : ℝ :=
  if r ∈ d.output then
    Real.exp (-d.b * d.energy r) * d.weight ∅ r γ * ∏ j, (d.rules j).pass r
  else 0

omit [DecidableEq X] [DecidableEq Y] in
lemma endDensity_nonneg (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d)
    (r : State X Y n) (γ : d.Collection) : 0 ≤ endDensity d r γ := by
  unfold endDensity
  split_ifs with hr
  · refine mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((h.fibre r (hd.domains.2.2.2.2.2 hr)).1 γ)) (Finset.prod_nonneg fun j _ => ?_)
    obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := hd.normalized j
    exact (hp r).1
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma active_of_endDensity {r : State X Y n} {γ : d.Collection}
    (h : endDensity d r γ ≠ 0) : r ∈ d.output ∧ d.active ∅ r γ := by
  unfold endDensity at h
  split_ifs at h with hr
  · refine ⟨hr, by_contra fun ha => h ?_⟩
    unfold StepData.weight
    rw [ite_eq_right ha, mul_zero, zero_mul]
  · exact absurd rfl h

omit [DecidableEq X] [DecidableEq Y] in
lemma measurable_endDensity (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d) :
    Measurable fun z : State X Y n × d.Collection => endDensity d z.1 z.2 := by
  classical
  unfold endDensity
  refine Measurable.ite (measurable_fst hd.domains.2.2.1) ?_ measurable_const
  have hw : Measurable fun z : State X Y n × d.Collection => d.weight ∅ z.1 z.2 :=
    h.weight_meas
  have hp : Measurable fun r : State X Y n => ∏ j, (d.rules j).pass r :=
    Finset.measurable_prod _ fun j _ => by
      obtain ⟨-, -, hm, -⟩ := hd.normalized j
      exact hm
  exact (((measurable_const.mul (hd.energy.1.comp measurable_fst)).exp).mul hw).mul
    (hp.comp measurable_fst)

omit [DecidableEq X] [DecidableEq Y] in
lemma measurable_inWeight (hd : RuleProperties d C P c₀ cPath) : Measurable d.inWeight := by
  classical
  unfold StepData.inWeight
  refine Measurable.ite hd.domains.1.measurableSet ?_ measurable_const
  exact ((measurable_const.mul hd.energy.1).exp).mul
    (Finset.measurable_prod _ fun z _ => (hd.cutoff z).1)

omit [DecidableEq X] [DecidableEq Y] in
/-- Integrals against the incoming law. -/
lemma lintegral_input (hd : RuleProperties d C P c₀ cPath) (φ : State X Y n → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ w, φ w ∂d.input = (ENNReal.ofReal (∫ r, d.inWeight r ∂d.area))⁻¹ *
      ∫⁻ w, ENNReal.ofReal (d.inWeight w) * φ w ∂d.area := by
  have hm : (d.area.withDensity fun r => ENNReal.ofReal (d.inWeight r)) Set.univ =
      ENNReal.ofReal (∫ r, d.inWeight r ∂d.area) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hd.normalizer.1
        (Filter.Eventually.of_forall (inWeight_nonneg hd))]
  unfold StepData.input normalize
  rw [lintegral_smul_measure, hm, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul d.area (measurable_inWeight hd).ennreal_ofReal hφ]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The identity of the densities, for every run on all labels (P2:L1847–1857). -/
lemma word_density (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d) (g : d.Word)
    (hg : g.Valid) (hu : g.1.1 = Finset.univ) (r : State X Y n)
    [Decidable (Collection.Valid d.cap g.collection)] :
    d.jacobian g r * d.inWeight (g.undo r) * (∏ i, d.attemptDensity g r i) *
        (if Collection.Valid d.cap g.collection then 1 else 0) =
      endDensity d r g.collection := by
  classical
  obtain ⟨⟨S, o⟩, x⟩ := g
  change S = Finset.univ at hu
  subst hu
  have hv := (valid_iff d.rules _).mp hg
  have key := run_density (d := d) (o := o) (x := x) hd ⟨hv.2.1, hv.2.2⟩
    (h.inter _ hg rfl) h.support r
  unfold endDensity
  convert key

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
/-- A function of the word and the state is measurable if it is so on every shape.  The
function is a variable, so that no definition is unfolded to check this. -/
lemma measurable_state_word (d : StepData X Y (Site R R) J n) {γ : Type*}
    [MeasurableSpace γ] (G : d.Word → State X Y n → γ)
    (h : ∀ s : Shape J d.budget, Measurable fun q : ((s.1 → ℝ) × Marks d.rules s) ×
      State X Y n => G ⟨s, q.1⟩ q.2) :
    Measurable fun z : State X Y n × d.Word => G z.2 z.1 :=
  measurable_prodSigma fun s => (h s).comp measurable_swap

omit [DecidableEq X] [DecidableEq Y] in
/-- The forward density is jointly measurable. -/
lemma measurable_forwardDensity (hd : RuleProperties d C P c₀ cPath) :
    Measurable fun z : State X Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2) :=
  measurable_state_word d (fun g r => ENNReal.ofReal (d.forwardDensity ∅ r g))
    fun s => HistoryRunLaw.measurable_forwardDensity_shape hd.normalized ∅ s

omit [DecidableEq X] [DecidableEq Y] in
/-- The integral over the runs, at the output state (P2:L1839–1857). -/
lemma lintegral_word (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d)
    (g : d.Word) (hg : g.Valid) (hu : g.1.1 = Finset.univ)
    (G : State X Y n × d.Collection → ℝ≥0∞) (hG : Measurable G)
    (hV : ∀ p, ¬ Collection.Valid d.cap p.2 → G p = 0) :
    ∫⁻ w, ENNReal.ofReal (d.inWeight w) *
        (ENNReal.ofReal (d.forwardDensity ∅ w g) * G (g.finish w)) ∂d.area =
      ∫⁻ r, ENNReal.ofReal (endDensity d r g.collection) * G (r, g.collection) ∂d.area := by
  classical
  have hrun : ∀ r, runState (g.undo r) g.attempts = r := fun r => by
    rw [word_undo]
    exact runState_undoList d _ r
  have hfin : Measurable fun w : State X Y n => g.finish w :=
    h.run_meas.comp (measurable_prodMk_right (y := g))
  have hf : Measurable fun w : State X Y n => ENNReal.ofReal (d.forwardDensity ∅ w g) :=
    (measurable_app (measurable_forwardDensity hd) (measurable_prodMk_right (y := g)) :)
  have hφ : Measurable fun w : State X Y n => ENNReal.ofReal (d.inWeight w) *
      (ENNReal.ofReal (d.forwardDensity ∅ w g) * G (g.finish w)) :=
    (measurable_inWeight hd).ennreal_ofReal.mul (hf.mul (measurable_app hG hfin :))
  rw [lintegral_area_word hd g hφ]
  refine lintegral_congr fun r => ?_
  have hD : d.forwardDensity ∅ (g.undo r) g = ∏ i, d.attemptDensity g r i := by
    rw [forwardDensity_eq_prod, hrun]
  have hF : g.finish (g.undo r) = (r, g.collection) := by
    unfold Word.finish
    rw [hrun]
  rw [hD, hF, ← word_density hd h g hg hu r]
  by_cases hv : Collection.Valid d.cap g.collection
  · rw [ite_eq_left hv, mul_one,
      ENNReal.ofReal_mul (mul_nonneg (jacobian_pos hd g r).le (inWeight_nonneg hd _)),
      ENNReal.ofReal_mul (jacobian_pos hd g r).le]
    ring
  · rw [hV (r, g.collection) hv]
    simp only [mul_zero]

omit [DecidableEq X] [DecidableEq Y] in
/-- The run law integrates as the sum over all runs of the integrals at the output. -/
lemma lintegral_run (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d)
    (G : State X Y n × d.Collection → ℝ≥0∞) (hG : Measurable G)
    (hV : ∀ p, ¬ Collection.Valid d.cap p.2 → G p = 0) :
    ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw ∅ =
      (ENNReal.ofReal (∫ r, d.inWeight r ∂d.area))⁻¹ *
        ∫⁻ r, ∫⁻ g in fullRuns d.rules,
          ENNReal.ofReal (endDensity d r g.collection) * G (r, g.collection)
            ∂wordReference ∂d.area := by
  classical
  have hμ : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hd.normalized j).1
  have hmk : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsProbabilityMeasure (markReference (rules := d.rules) s i) :=
    fun s i => markReference_prob d.rules hμ s i
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    infer_instance
  have : IsProbabilityMeasure d.input := by
    have := h.run_prob
    rw [← h.run_fst]
    exact ⟨by rw [Measure.map_apply measurable_fst .univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure d.input
  have hfin := h.run_meas
  have hf := measurable_forwardDensity hd
  have hint : Measurable fun z : State X Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2) * G (z.2.finish z.1) :=
    hf.mul (measurable_app hG hfin :)
  have hfin₀ := (measurable_app hfin (measurable_prodMk_left (x := w₀)) :)
  have hcol : Measurable fun g : d.Word => g.collection :=
    (measurable_app measurable_snd hfin₀ :)
  have hK : Measurable fun p : State X Y n × d.Word =>
      ENNReal.ofReal (endDensity d p.1 p.2.collection) * G (p.1, p.2.collection) := by
    have hp : Measurable fun p : State X Y n × d.Word => (p.1, p.2.collection) :=
      measurable_fst.prodMk
        (measurable_app hcol (measurable_snd (α := State X Y n) (β := d.Word)) :)
    have he := (measurable_app (measurable_endDensity hd h) hp :)
    have hGp := (measurable_app hG hp :)
    exact he.ennreal_ofReal.mul hGp
  change ∫⁻ z, G (z.2.finish z.1) ∂(d.input.prod
      (wordReference.restrict (fullRuns d.rules))).withDensity
        (fun z => ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2)) = _
  have h1 : ∫⁻ z, G (z.2.finish z.1) ∂(d.input.prod
      (wordReference.restrict (fullRuns d.rules))).withDensity
        (fun z => ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2)) =
      ∫⁻ z, ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2) * G (z.2.finish z.1)
        ∂d.input.prod (wordReference.restrict (fullRuns d.rules)) :=
    lintegral_withDensity_eq_lintegral_mul _ hf (hG.comp hfin)
  rw [h1, lintegral_prod_symm _ hint.aemeasurable]
  have := h.area_prob
  have h2 : ∫⁻ g in fullRuns d.rules, ∫⁻ w,
        ENNReal.ofReal (d.forwardDensity ∅ w g) * G (g.finish w) ∂d.input ∂wordReference =
      ∫⁻ g in fullRuns d.rules, (ENNReal.ofReal (∫ r, d.inWeight r ∂d.area))⁻¹ *
        ∫⁻ r, ENNReal.ofReal (endDensity d r g.collection) * G (r, g.collection) ∂d.area
          ∂wordReference := by
    refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_fullRuns d.rules)).mpr
      (Filter.Eventually.of_forall fun g hg => ?_))
    have hm : Measurable fun w : State X Y n =>
        ENNReal.ofReal (d.forwardDensity ∅ w g) * G (g.finish w) :=
      (measurable_app hint (measurable_prodMk_right (y := g)) :)
    exact (lintegral_input hd _ hm).trans
      (congrArg _ (lintegral_word hd h g hg.1 hg.2 G hG hV))
  have hswap := lintegral_lintegral_swap (μ := wordReference.restrict (fullRuns d.rules))
    (ν := d.area) (f := fun (g : d.Word) r =>
      ENNReal.ofReal (endDensity d r g.collection) * G (r, g.collection))
    (hK.comp measurable_swap).aemeasurable
  refine h2.trans ?_
  rw [lintegral_const_mul _ hK.lintegral_prod_left', hswap]

omit [DecidableEq X] [DecidableEq Y] in
/-- The joint law integrates as an iterated integral. -/
lemma lintegral_joint (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d)
    (F : State X Y n × d.Collection → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂d.jointLaw = ∫⁻ r, ∫⁻ γ,
      ENNReal.ofReal (endDensity d r γ / ∫ r, d.inWeight r ∂d.area) * F (r, γ)
        ∂(d.weights ∅).reference ∂d.area := by
  classical
  have := h.ref_finite
  have := h.area_prob
  have hm : Measurable fun z : State X Y n × d.Collection =>
      ENNReal.ofReal (endDensity d z.1 z.2 / ∫ r, d.inWeight r ∂d.area) :=
    ((measurable_endDensity hd h).div_const _).ennreal_ofReal
  have he : d.jointLaw = (d.area.prod (d.weights ∅).reference).withDensity fun z =>
      ENNReal.ofReal (endDensity d z.1 z.2 / ∫ r, d.inWeight r ∂d.area) := by
    unfold StepData.jointLaw endDensity
    congr 1
    funext z
    congr 1
    split_ifs
    · rfl
    · rw [zero_div]
  rw [he, lintegral_withDensity_eq_lintegral_mul _ hm hF,
    lintegral_prod _ (hm.mul hF).aemeasurable]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The law of the runs at their output is the joint law (P2:L1804–1808, L1839–1864). -/
lemma map_finish (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d) :
    (d.runLaw ∅).map (fun z => z.2.finish z.1) = d.jointLaw := by
  classical
  have hμ : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (hd.normalized j).1
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hfin := h.run_meas
  let V : Set (State X Y n × d.Collection) := {p | Collection.Valid d.cap p.2}
  have hVm : MeasurableSet V := measurable_snd (measurableSet_collectionValid d.rules d.cap)
  set G := V.indicator F with hGdef
  have hG : Measurable G := hF.indicator hVm
  have hV : ∀ p, ¬ Collection.Valid d.cap p.2 → G p = 0 := fun p hp =>
    Set.indicator_of_notMem (s := V) hp F
  have h1 : ∫⁻ z, F (z.2.finish z.1) ∂d.runLaw ∅ = ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw ∅ := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.run_ae] with z hz
    exact (Set.indicator_of_mem (s := V) (show z.2.finish z.1 ∈ V from hz.1) F).symm
  rw [lintegral_map hF hfin, h1, lintegral_run hd h G hG hV, lintegral_joint hd h F hF]
  have := h.ref_finite
  have hZ : 0 < ∫ r, d.inWeight r ∂d.area := hd.normalizer.2
  have hstep : ∀ r, ∫⁻ g in fullRuns d.rules,
      ENNReal.ofReal (endDensity d r g.collection) * G (r, g.collection) ∂wordReference =
      ∫⁻ γ, ENNReal.ofReal (endDensity d r γ) * F (r, γ) ∂(d.weights ∅).reference := by
    intro r
    set Φ : d.Collection → ℝ≥0∞ := fun γ => ENNReal.ofReal (endDensity d r γ) * F (r, γ)
      with hΦdef
    have hΦ : Measurable Φ :=
      (((measurable_endDensity hd h).comp measurable_prodMk_left).ennreal_ofReal).mul
        (hF.comp measurable_prodMk_left)
    have hne : ∀ γ, Φ γ ≠ 0 → r ∈ d.output ∧ d.active ∅ r γ := by
      intro γ hγ
      refine active_of_endDensity fun h0 => hγ ?_
      rw [hΦdef]
      change ENNReal.ofReal (endDensity d r γ) * _ = 0
      rw [h0, ENNReal.ofReal_zero, zero_mul]
    have hcol : Measurable fun g : d.Word => g.collection := by
      have : IsProbabilityMeasure d.input := by
        have := h.run_prob
        rw [← h.run_fst]
        exact ⟨by
          rw [Measure.map_apply measurable_fst .univ, Set.preimage_univ, measure_univ]⟩
      obtain ⟨w₀⟩ := nonempty_of_isProbabilityMeasure d.input
      exact measurable_snd.comp (hfin.comp (measurable_prodMk_left (x := w₀)))
    have h2 := lintegral_collection d.rules hμ hΦ (cap := d.cap)
      (fun γ hγ => (hne γ hγ).2.2.1)
      (fun γ hγ => h.recon r (hne γ hγ).1 γ (hne γ hγ).2)
      (hΦ.comp hcol)
    refine Eq.trans (lintegral_congr fun g => ?_) h2
    by_cases hv : Collection.Valid d.cap g.collection
    · exact congrArg _ (Set.indicator_of_mem (s := V) (show (r, g.collection) ∈ V from hv) F)
    · have h0 : endDensity d r g.collection = 0 :=
        by_contra fun h0 => hv (active_of_endDensity h0).2.2.1
      change _ = ENNReal.ofReal (endDensity d r g.collection) * _
      rw [h0, ENNReal.ofReal_zero, zero_mul, zero_mul]
  rw [lintegral_congr hstep]
  have hm : Measurable fun p : State X Y n × d.Collection =>
      ENNReal.ofReal (endDensity d p.1 p.2) * F p :=
    (measurable_endDensity hd h).ennreal_ofReal.mul hF
  rw [← lintegral_const_mul _ hm.lintegral_prod_right']
  refine lintegral_congr fun r => ?_
  rw [← lintegral_const_mul _ (f := fun γ => ENNReal.ofReal (endDensity d r γ) * F (r, γ))
    (hm.comp measurable_prodMk_left)]
  refine lintegral_congr fun γ => ?_
  rw [ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul, mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
/-- The joint law is carried by active collections over the output domain. -/
lemma ae_joint (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d) :
    ∀ᵐ z ∂d.jointLaw, z.1 ∈ d.output ∧ d.active ∅ z.1 z.2 := by
  classical
  unfold StepData.jointLaw
  refine (ae_withDensity_iff ?_).mpr (Filter.Eventually.of_forall fun z hz => ?_)
  · refine Measurable.ennreal_ofReal ?_
    have he : (fun z : State X Y n × d.Collection =>
        if z.1 ∈ d.output then
          Real.exp (-d.b * d.energy z.1) * d.weight ∅ z.1 z.2 *
            (∏ j, (d.rules j).pass z.1) / (∫ r, d.inWeight r ∂d.area)
        else 0) =
        fun z => endDensity d z.1 z.2 / ∫ r, d.inWeight r ∂d.area := by
      funext z
      unfold endDensity
      split_ifs
      · rfl
      · rw [zero_div]
    rw [he]
    exact (measurable_endDensity hd h).div_const _
  · refine active_of_endDensity fun h0 => hz ?_
    unfold endDensity at h0
    split_ifs at h0 ⊢
    · rw [h0, zero_div, ENNReal.ofReal_zero]
    · exact ENNReal.ofReal_zero

omit [DecidableEq X] [DecidableEq Y] in
/-- Undoing the retained collection recovers the incoming law. -/
lemma map_undo (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d) :
    d.jointLaw.map (fun z => Collection.undo z.2 z.1) = d.input := by
  have hu := HistorySiteOmission.measurable_collection_undo (budget := d.budget) hd.normalized
  rw [← map_finish hd h, Measure.map_map hu h.run_meas, ← h.run_fst]
  refine Measure.map_congr ?_
  filter_upwards [h.run_ae] with z hz
  exact hz.2

omit [DecidableEq X] [DecidableEq Y] in
/-- The joint law is the reverse kernel over its endpoint marginal. -/
lemma joint_eq_bind (hd : RuleProperties d C P c₀ cPath) (h : JointInputs d) :
    d.jointLaw = (d.jointLaw.map Prod.fst).bind (d.weights ∅).joint := by
  classical
  have := h.ref_finite
  have := h.area_prob
  set c := ∫ r, d.inWeight r ∂d.area with hc
  have hwm : Measurable fun p : State X Y n × d.Collection => d.weight ∅ p.1 p.2 :=
    h.weight_meas
  have hZm : Measurable fun r : State X Y n => (d.weights ∅).Z r :=
    (hwm.stronglyMeasurable.integral_prod_right'
      (ν := (d.weights ∅).reference)).measurable
  have hlaw : Measurable fun p : State X Y n × d.Collection =>
      ENNReal.ofReal (d.weight ∅ p.1 p.2 / (d.weights ∅).Z p.1) :=
    (hwm.div (hZm.comp measurable_fst)).ennreal_ofReal
  have hjoint : ∀ (r : State X Y n) (F : State X Y n × d.Collection → ℝ≥0∞), Measurable F →
      ∫⁻ z, F z ∂(d.weights ∅).joint r = ∫⁻ γ,
        ENNReal.ofReal (d.weight ∅ r γ / (d.weights ∅).Z r) * F (r, γ)
          ∂(d.weights ∅).reference := by
    intro r F hF
    unfold HistoryWeights.joint HistoryWeights.law
    rw [lintegral_map hF measurable_prodMk_left]
    exact lintegral_withDensity_eq_lintegral_mul _ (hlaw.comp measurable_prodMk_left)
      (hF.comp measurable_prodMk_left)
  have hjm : Measurable fun r : State X Y n => (d.weights ∅).joint r := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have he : (fun r => (d.weights ∅).joint r E) = fun r => ∫⁻ γ,
        ENNReal.ofReal (d.weight ∅ r γ / (d.weights ∅).Z r) * E.indicator 1 (r, γ)
          ∂(d.weights ∅).reference := by
      funext r
      rw [← lintegral_indicator_one hE]
      exact hjoint r _ (measurable_one.indicator hE)
    rw [he]
    exact (hlaw.mul (measurable_one.indicator hE)).lintegral_prod_right'
  set m : State X Y n → ℝ≥0∞ := fun r =>
    ∫⁻ γ, ENNReal.ofReal (endDensity d r γ / c) ∂(d.weights ∅).reference with hmdef
  have hem : Measurable fun p : State X Y n × d.Collection =>
      ENNReal.ofReal (endDensity d p.1 p.2 / c) :=
    ((measurable_endDensity hd h).div_const _).ennreal_ofReal
  have hm : Measurable m := hem.lintegral_prod_right'
  have hfst : d.jointLaw.map Prod.fst = d.area.withDensity m := by
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have h3 : ∫⁻ r, F r ∂d.area.withDensity m = ∫⁻ r, m r * F r ∂d.area :=
      lintegral_withDensity_eq_lintegral_mul d.area hm hF
    rw [lintegral_map hF measurable_fst,
      lintegral_joint hd h (fun z => F z.1) (hF.comp measurable_fst), h3]
    refine lintegral_congr fun r => ?_
    exact lintegral_mul_const (F r) (hem.comp (measurable_prodMk_left (x := r)))
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hin : Measurable fun r => ∫⁻ z, F z ∂(d.weights ∅).joint r :=
    (Measure.measurable_lintegral hF).comp hjm
  have h4 : ∫⁻ r, ∫⁻ z, F z ∂(d.weights ∅).joint r ∂d.area.withDensity m =
      ∫⁻ r, m r * ∫⁻ z, F z ∂(d.weights ∅).joint r ∂d.area :=
    lintegral_withDensity_eq_lintegral_mul d.area hm hin
  rw [Measure.lintegral_bind hjm.aemeasurable hF.aemeasurable, hfst, h4,
    lintegral_joint hd h F hF]
  refine lintegral_congr fun r => ?_
  rw [← hc, hjoint r F hF, ← lintegral_const_mul]
  swap
  · exact (hlaw.comp measurable_prodMk_left).mul (hF.comp measurable_prodMk_left)
  refine lintegral_congr fun γ => ?_
  rw [← mul_assoc]
  refine congrArg (· * F (r, γ)) ?_
  by_cases hr : r ∈ d.output
  swap
  · have h0 : ∀ γ, endDensity d r γ = 0 := fun γ => ite_eq_right hr
    simp [hmdef, h0]
  obtain ⟨hnn, hint, hZ1⟩ := h.fibre r (hd.domains.2.2.2.2.2 hr)
  have hZ0 : 0 < (d.weights ∅).Z r := lt_of_lt_of_le one_pos hZ1
  set a : ℝ := Real.exp (-d.b * d.energy r) * (∏ j, (d.rules j).pass r) / c with ha
  have ha0 : 0 ≤ a := by
    refine div_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => ?_))
      hd.normalizer.2.le
    obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := hd.normalized j
    exact (hp r).1
  have he : ∀ γ, endDensity d r γ / c = a * d.weight ∅ r γ := by
    intro γ
    unfold endDensity
    rw [ite_eq_left hr, ha]
    ring
  have hmr : m r = ENNReal.ofReal a * ENNReal.ofReal ((d.weights ∅).Z r) := by
    have hZe : ENNReal.ofReal ((d.weights ∅).Z r) =
        ∫⁻ γ, ENNReal.ofReal (d.weight ∅ r γ) ∂(d.weights ∅).reference :=
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
    rw [hZe, ← lintegral_const_mul]
    swap
    · exact (hwm.comp measurable_prodMk_left).ennreal_ofReal
    exact lintegral_congr fun γ => by rw [he, ENNReal.ofReal_mul ha0]
  rw [he, hmr, mul_assoc, ← ENNReal.ofReal_mul hZ0.le, mul_div_cancel₀ _ hZ0.ne',
    ← ENNReal.ofReal_mul ha0]

end

end SigmaModel.HistoryJointLaw

namespace SigmaModel

open SigmaModel.Hist

/-- p.cpt.history/joint, P2:L1804–1808, L1839–1864. -/
theorem HistoryJointLaw.proof : HistoryJointLaw.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcP R hR _ X Y J _ _ _ _ _ _ d hd hs
  have hrun := HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs ∅
  have hnorm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs ∅
    MeasurableSet.empty
  have h : HistoryJointLaw.JointInputs d :=
    { run_ae := hrun.2.2.2.2
      area_prob := by
        have := isProbabilityMeasure_sphUnif (n := n) (by omega)
        unfold StepData.area productUnif
        infer_instance
      run_prob := hrun.1
      run_fst := hrun.2.2.1
      run_meas := hrun.2.2.2.1
      inter := fun g hg hu =>
        (HistoryInterleaving.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs g hg hu).2
      support := fun r hr γ hγ hm =>
        ((HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hd hs).1
          r hr γ hγ hm).1
      recon := fun r hr γ ha => by
        obtain ⟨g, hg, hu, hc, -⟩ := (HistorySupportedReconstruction.proof n hn C P c₀ cPath
          hC hc₀ hcP R hR X Y J d hd hs r hr γ ha).2
        exact ⟨g, hg, hu, hc⟩
      ref_finite := hnorm.1
      weight_meas := hnorm.2.2.1
      fibre := fun r hr => ⟨hnorm.2.2.2.2.1 r hr, (hnorm.2.2.2.2.2 r hr).1,
        (hnorm.2.2.2.2.2 r hr).2.1⟩ }
  exact ⟨HistoryJointLaw.map_finish hd h, HistoryJointLaw.ae_joint hd h,
    HistoryJointLaw.map_undo hd h, HistoryJointLaw.joint_eq_bind hd h⟩

end SigmaModel

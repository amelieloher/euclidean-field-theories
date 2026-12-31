module

public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Proofs.Hist.EndKernels.Measure

/-!
# Output densities of one step without observations (P2:L1804–1815, L1883–1890)

The output density with omitted labels is the law of the histories over its own marginal.
The second part identifies the state space of the initial and terminal steps with the
configurations. The facts on the history weights are those of HistoryNormalisation.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistEndKernels

section General

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The history weights of the unrestricted step on its chart. -/
structure Weighted (d : StepData X Y (Site R R) J n) : Prop where
  finite : IsFiniteMeasure (d.weights ∅).reference
  measurable : Measurable (Function.uncurry (d.weights ∅).weight)
  undo : Measurable (Function.uncurry (d.weights ∅).undo)
  good : ∀ r ∈ d.chart, Integrable ((d.weights ∅).weight r) (d.weights ∅).reference ∧
    (∀ γ, 0 ≤ (d.weights ∅).weight r γ) ∧ 0 < (d.weights ∅).Z r
  one_le : ∀ r ∈ d.chart, 1 ≤ d.Z ∅ r

theorem weighted_of_normalisation (hNorm : HistoryNormalisation.Stmt) (hn : 3 ≤ n)
    {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcp : 0 < cPath)
    (hR : 3 ≤ R) (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P) :
    Weighted d := by
  obtain ⟨hfin, -, hm, hu, hnn, hz⟩ :=
    hNorm n hn C P c₀ cPath hC hc₀ hcp R hR X Y J d hp hs ∅ MeasurableSet.empty
  exact ⟨hfin, hm, hu, fun r hr => ⟨(hz r hr).1, hnn r hr, lt_of_lt_of_le one_pos (hz r hr).2.1⟩,
    fun r hr => (hz r hr).2.1⟩

/-- The density of the output without the histories. -/
@[expose] noncomputable def outDensity (d : StepData X Y (Site R R) J n) (L : Finset J)
    (E : Set (State X Y n)) (r : State X Y n) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (if r ∈ d.output ∩ E then
    Real.exp (-d.b * d.energy r) * (∏ j ∈ Finset.univ \ L, (d.rules j).pass r) /
      (∫ r, d.inWeight r ∂d.area)
  else 0)

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [NeZero R] in
theorem isFiniteMeasure_area (hn : 0 < n) : IsFiniteMeasure d.area := by
  have := isProbabilityMeasure_sphUnif hn
  unfold StepData.area productUnif
  infer_instance

omit [DecidableEq X] [DecidableEq Y] in
theorem measurable_outDensity {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) (L : Finset J) {E : Set (State X Y n)}
    (hE : MeasurableSet E) : Measurable (outDensity d L E) := by
  classical
  refine Measurable.ennreal_ofReal (Measurable.ite (hp.domains.2.2.1.inter hE) ?_
    measurable_const)
  exact ((measurable_const.mul hp.energy.1).exp.mul
    (Finset.measurable_prod _ fun j _ => (hp.normalized j).2.2.1)).div_const _

omit [DecidableEq X] [DecidableEq Y] in
theorem chart_of_outDensity {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) (L : Finset J) (E : Set (State X Y n))
    (r : State X Y n) (h : outDensity d L E r ≠ 0) : r ∈ d.chart := by
  classical
  by_contra hr
  apply h
  have : r ∉ d.output ∩ E := fun hm => hr (hp.domains.2.2.2.2.2 hm.1)
  simp only [outDensity, ite_eq_right this, ENNReal.ofReal_zero]

omit [DecidableEq X] [DecidableEq Y] in
theorem omittedJoint_density {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath)
    (hpass : ∀ r ∈ d.output, ∀ j, 0 ≤ (d.rules j).pass r)
    (L : Finset J) (E : Set (State X Y n)) :
    d.omittedJoint L E = (d.area.prod (d.weights ∅).reference).withDensity fun z =>
      outDensity d L E z.1 * ENNReal.ofReal ((d.weights ∅).weight z.1 z.2) := by
  classical
  unfold StepData.omittedJoint
  congr 1
  funext z
  unfold outDensity
  by_cases hz : z.1 ∈ d.output ∩ E
  · have h0 : 0 ≤ Real.exp (-d.b * d.energy z.1) *
        (∏ j ∈ Finset.univ \ L, (d.rules j).pass z.1) / (∫ r, d.inWeight r ∂d.area) :=
      div_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Finset.prod_nonneg fun j _ => hpass _ hz.1 j)) hp.normalizer.2.le
    rw [ite_eq_left hz, ite_eq_left hz, ← ENNReal.ofReal_mul h0]
    change ENNReal.ofReal (_ * d.weight ∅ z.1 z.2 * _ / _) =
      ENNReal.ofReal (_ * d.weight ∅ z.1 z.2)
    congr 1
    ring
  · rw [ite_eq_right hz, ite_eq_right hz, ENNReal.ofReal_zero, zero_mul]

omit [DecidableEq X] [DecidableEq Y] in
/-- The omitted output is the history law over its marginal. -/
theorem omittedJoint_eq_bind {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) (hw : Weighted d) (hn : 0 < n)
    (hpass : ∀ r ∈ d.output, ∀ j, 0 ≤ (d.rules j).pass r)
    (L : Finset J) {E : Set (State X Y n)} (hE : MeasurableSet E) :
    d.omittedJoint L E =
      (d.area.withDensity fun r => outDensity d L E r * ENNReal.ofReal (d.Z ∅ r)).bind
        (d.weights ∅).joint := by
  have := hw.finite
  have := isFiniteMeasure_area (d := d) hn
  rw [omittedJoint_density hp hpass]
  exact withDensity_prod_eq_bind (d.weights ∅) d.area hw.measurable
    (measurable_outDensity hp L hE)
    (fun r hr => hw.good r (chart_of_outDensity hp L E r hr))

omit [DecidableEq X] [DecidableEq Y] in
theorem omittedJoint_map_fst {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (hp : RuleProperties d C P c₀ cPath) (hw : Weighted d) (hn : 0 < n)
    (hpass : ∀ r ∈ d.output, ∀ j, 0 ≤ (d.rules j).pass r)
    (L : Finset J) {E : Set (State X Y n)} (hE : MeasurableSet E) :
    (d.omittedJoint L E).map Prod.fst =
      d.area.withDensity fun r => outDensity d L E r * ENNReal.ofReal (d.Z ∅ r) := by
  have := hw.finite
  have := isFiniteMeasure_area (d := d) hn
  rw [omittedJoint_density hp hpass]
  exact map_fst_withDensity_prod (d.weights ∅) d.area hw.measurable
    (measurable_outDensity hp L hE)
    (fun r hr => hw.good r (chart_of_outDensity hp L E r hr))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem jointLaw_eq_omittedJoint : d.jointLaw = d.omittedJoint ∅ Set.univ := by
  classical
  unfold StepData.jointLaw StepData.omittedJoint
  refine congrArg _ (funext fun z => congrArg _ ?_)
  rw [Finset.sdiff_empty]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ⟨h1, Set.mem_univ _⟩).elim
  · exact (h1 h2.1).elim
  · rfl

end General

section NoObservation

variable {R n : ℕ} [NeZero R]

theorem prod_noObservation (g : Empty → ℝ) : ∏ y, g y = 1 := Fintype.prod_empty g

/-- With no observation sites the state is the configuration. -/
@[expose] def spinEquiv : Config (Site R R) n ≃ᵐ State (Site R R) Empty n where
  toFun := spinState
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  measurable_toFun := by
    change Measurable fun q : Config (Site R R) n => (q, (noObservation : Config Empty n))
    exact measurable_id.prodMk measurable_const
  measurable_invFun := measurable_fst

omit [NeZero R] in
theorem map_fst_map_spinEquiv (μ : Measure (Config (Site R R) n)) :
    (μ.map spinEquiv).map Prod.fst = μ := by
  rw [Measure.map_map measurable_fst spinEquiv.measurable]
  exact Measure.map_id

variable {J : Type} [Fintype J] [LinearOrder J]
  (d : StepData (Site R R) Empty (Site R R) J n)

omit [Fintype J] [LinearOrder J] in
theorem area_eq_map (hn : 0 < n) :
    d.area = (productUnif (Site R R) n).map spinEquiv := by
  have := isProbabilityMeasure_sphUnif hn
  have he : productUnif Empty n = Measure.dirac (noObservation : Config Empty n) :=
    Measure.pi_of_empty _ _
  have : SFinite (productUnif (Site R R) n) := by unfold productUnif; infer_instance
  unfold StepData.area
  rw [he, Measure.prod_dirac]
  rfl

omit [Fintype J] [LinearOrder J] in
theorem area_withDensity (hn : 0 < n) (F : State (Site R R) Empty n → ℝ≥0∞) :
    d.area.withDensity F =
      ((productUnif (Site R R) n).withDensity fun q => F (spinState q)).map spinEquiv := by
  rw [area_eq_map d hn, withDensity_map_equiv]
  rfl

omit [Fintype J] [LinearOrder J] in
theorem integral_area (hn : 0 < n) (f : State (Site R R) Empty n → ℝ) :
    ∫ r, f r ∂d.area = ∫ q, f (spinState q) ∂productUnif (Site R R) n := by
  rw [area_eq_map d hn, integral_map_equiv]
  rfl

omit [Fintype J] [LinearOrder J] in
theorem integrable_inWeight_spin (hn : 0 < n) (h : Integrable d.inWeight d.area) :
    Integrable (fun q => d.inWeight (spinState q)) (productUnif (Site R R) n) := by
  rw [area_eq_map d hn] at h
  exact (integrable_map_equiv spinEquiv _).mp h

omit [Fintype J] [LinearOrder J] in
/-- The first marginal of the input, from the density of the configurations. -/
theorem input_map_fst (hn : 0 < n) :
    d.input.map Prod.fst = normalize ((productUnif (Site R R) n).withDensity fun q =>
      ENNReal.ofReal (d.inWeight (spinState q))) := by
  unfold StepData.input
  rw [area_withDensity d hn,
    ← Bg.LawTower.normalize_map _ spinEquiv.measurable, map_fst_map_spinEquiv]

end NoObservation

end SigmaModel.HistEndKernels

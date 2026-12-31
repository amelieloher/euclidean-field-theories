module

public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.CutoffSupport
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.EndKernels.Omitted

/-!
# HistoryInitialKernel (P2:L1809, L1874, L1917)

The initial input and its enlarged versions are the torus law. The output marginal is the
compact law of the initial energy and the laws with omitted cutoffs have the compact
normalizer. The two normalizers agree because the joint law has mass one. Open inputs:
HistoryNormalisation and HistoryJointLaw.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.CompactLaws
open scoped ENNReal

namespace SigmaModel.HistEndKernels

variable {R n : ℕ} [NeZero R]

theorem chart_of_ecut_lt {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    {q : Config (Site R R) n} (hq : Ecut t.rate q < 8 * t.T) : q ∈ chart t.τ := by
  intro e
  have hτ : 0 < t.τ := hg.1.2.2.2.2.1
  by_contra h
  have hpow := Real.rpow_le_rpow hτ.le (not_lt.mp h) (by norm_num [p] : 0 ≤ p)
  linarith [chord_rpow_le_ecut t.rate q e, hg.2.1]

theorem ecut_lt_of_cutoffs {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    (hn : 3 ≤ n) (hR : 3 ≤ R) {q : Config (Site R R) n} (hq : (∏ x, t.χ q x) ≠ 0) :
    Ecut t.rate q < 8 * t.T := by
  have hT : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have := (CompactCutoffSupport.proof t hg.1 n R hn hR q (hg.2.2 q)).1 hq
  linarith

section Initial

variable [LinearOrder (InitialLabel R)]
  {d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n} {t : Tests}

private theorem initial_inWeight (h : InitialStep d t) (hb : d.b ≠ 0)
    (q : Config (Site R R) n) :
    d.inWeight (spinState q) = Real.exp (-torusEnergy d.b q) := by
  obtain ⟨-, -, hchart, -, -, henergy, hcut, -⟩ := h
  have hm : spinState q ∈ d.chart := by rw [hchart]; trivial
  unfold StepData.inWeight
  rw [ite_eq_left hm, henergy]
  simp only [hcut, Finset.prod_const_one, mul_one]
  congr 1
  change -d.b * (torusEnergy d.b q / d.b) = _
  field_simp

private theorem initial_pass_prod (h : InitialStep d t) (D : Finset (Site R R))
    (q : Config (Site R R) n) :
    (∏ j ∈ Finset.univ \ initialCutoffLabels D, (d.rules j).pass (spinState q)) =
      Real.exp (-d.b * t.V q) * ∏ x ∈ Finset.univ \ D, t.χ q x := by
  obtain ⟨-, -, -, -, -, -, -, hpass⟩ := h
  have hset : (Finset.univ \ initialCutoffLabels D : Finset (InitialLabel R)) =
      (Finset.univ : Finset (Bond R)).disjSum (Finset.univ \ D) := by
    ext j
    cases j <;> simp [initialCutoffLabels]
  rw [hset, Finset.prod_disjSum]
  simp only [hpass, Tests.initialPass]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  exact mul_assoc _ _ _

private theorem initial_pass_nonneg (h : InitialStep d t) :
    ∀ r ∈ d.output, ∀ j, 0 ≤ (d.rules j).pass r := by
  obtain ⟨-, -, -, -, -, -, -, hpass⟩ := h
  intro r _ j
  rw [hpass]
  cases j with
  | inl e => exact (Real.exp_pos _).le
  | inr x => exact (t.cut.bounds _).1

/-- The output marginal with omitted cutoffs has the omitted weight as its density. -/
private theorem initial_density {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (h : InitialStep d t) (hg : CutoffGuards (R := R) (n := n) t)
    (hp : RuleProperties d C P c₀ cPath) (hw : Weighted d) (D : Finset (Site R R))
    (q : Config (Site R R) n) :
    outDensity d (initialCutoffLabels D) {r | r.1 ∈ badOutput t D} (spinState q) *
        ENNReal.ofReal (d.Z ∅ (spinState q)) =
      ENNReal.ofReal (omittedWeight t d.b
          (initialEnergy d.b fun q => d.Z ∅ (spinState q)) D q /
        ∫ r, d.inWeight r ∂d.area) := by
  classical
  have hb : d.b ≠ 0 := by
    have := hp.positive.2.1
    positivity
  have hpass := initial_pass_prod h D q
  obtain ⟨-, -, hchart, -, hout, henergy, -, -⟩ := h
  have hZ : 0 < d.Z ∅ (spinState q) :=
    lt_of_lt_of_le one_pos (hw.one_le _ (by rw [hchart]; trivial))
  have hmem : spinState q ∈ d.output ∩ {r | r.1 ∈ badOutput t D} ↔
      Ecut t.rate q < 8 * t.T ∧ ∀ x ∈ D, t.χ q x < 1 := by
    rw [hout]; rfl
  have hprod : (∏ x, if x ∈ D then (if t.χ q x < 1 then (1 : ℝ) else 0) else t.χ q x) =
      (∏ x ∈ Finset.univ \ D, t.χ q x) * if ∀ x ∈ D, t.χ q x < 1 then 1 else 0 := by
    rw [← Finset.prod_sdiff (Finset.subset_univ D)]
    congr 1
    · exact Finset.prod_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp hx).2
    · have h1 : (∏ x ∈ D, if x ∈ D then (if t.χ q x < 1 then (1 : ℝ) else 0) else t.χ q x) =
          ∏ x ∈ D, if t.χ q x < 1 then (1 : ℝ) else 0 :=
        Finset.prod_congr rfl fun x hx => ite_eq_left hx
      rw [h1]
      convert Finset.prod_boole (M₀ := ℝ) (s := D) (p := fun x => t.χ q x < 1)
  unfold outDensity omittedWeight
  by_cases hE : Ecut t.rate q < 8 * t.T
  · have hc := chart_of_ecut_lt hg hE
    rw [ite_eq_left (show q ∈ chart t.τ ∧ Ecut t.rate q < 8 * t.T from ⟨hc, hE⟩), hprod]
    by_cases hbad : ∀ x ∈ D, t.χ q x < 1
    · have hexp : Real.exp (-d.b * (initialEnergy d.b (fun q => d.Z ∅ (spinState q)) q +
          t.V q)) = Real.exp (-torusEnergy d.b q) * d.Z ∅ (spinState q) *
            Real.exp (-d.b * t.V q) := by
        rw [show -d.b * (initialEnergy d.b (fun q => d.Z ∅ (spinState q)) q + t.V q) =
          -torusEnergy d.b q + Real.log (d.Z ∅ (spinState q)) + -d.b * t.V q by
            unfold initialEnergy
            field_simp
            ring,
          Real.exp_add, Real.exp_add, Real.exp_log hZ]
      have henergy' : -d.b * d.energy (spinState q) = -torusEnergy d.b q := by
        rw [henergy]
        change -d.b * (torusEnergy d.b q / d.b) = _
        field_simp
      rw [ite_eq_left (hmem.mpr ⟨hE, hbad⟩), ite_eq_left hbad, mul_one,
        ← ENNReal.ofReal_mul' hZ.le, henergy', hexp]
      congr 1
      have hpass' : ∀ s : Finset (InitialLabel R),
          s = Finset.univ \ initialCutoffLabels D →
          (∏ j ∈ s, (d.rules j).pass (spinState q)) =
            Real.exp (-d.b * t.V q) * ∏ x ∈ Finset.univ \ D, t.χ q x := by
        rintro s rfl
        exact hpass
      rw [hpass' _ (by congr!)]
      ring
    · rw [ite_eq_right (fun h => hbad (hmem.mp h).2), ite_eq_right hbad, mul_zero, mul_zero,
        zero_div, ENNReal.ofReal_zero, zero_mul]
  · rw [ite_eq_right (fun h => hE (hmem.mp h).1), ite_eq_right fun h => hE h.2, zero_div,
      ENNReal.ofReal_zero, zero_mul]

end Initial

theorem omittedWeight_empty {t : Tests} (hg : CutoffGuards (R := R) (n := n) t)
    (hn : 3 ≤ n) (hR : 3 ≤ R) (b : ℝ) (U : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) : omittedWeight t b U ∅ q = compactWeight t b U q := by
  classical
  unfold omittedWeight compactWeight
  simp only [Finset.notMem_empty, ite_false]
  by_cases hc : q ∈ chart t.τ
  · by_cases hE : Ecut t.rate q < 8 * t.T
    · rw [ite_eq_left (show q ∈ chart t.τ ∧ Ecut t.rate q < 8 * t.T from ⟨hc, hE⟩),
        ite_eq_left hc]
    · have h0 : (∏ x, t.χ q x) = 0 := by
        by_contra h
        exact hE (ecut_lt_of_cutoffs hg hn hR h)
      rw [ite_eq_right fun h => hE h.2, ite_eq_left hc, h0, mul_zero]
  · rw [ite_eq_right fun h => hc h.1, ite_eq_right hc]

/-- A density whose total mass is one determines the normalizer. -/
theorem integrable_and_integral_of_lintegral_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hm : Measurable fun x => ENNReal.ofReal (f x))
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1) : ∫ x, f x ∂μ = 1 := by
  have hf : Measurable f := by
    have := hm.ennreal_toReal
    simpa only [ENNReal.toReal_ofReal (hn _)] using this
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
    hf.aestronglyMeasurable, h, ENNReal.toReal_one]

end SigmaModel.HistEndKernels

namespace SigmaModel

open HistEndKernels

/-- Initial compact output and input marginal, also with omitted cutoffs
(P2:L1809, L1874, L1917). -/
theorem HistoryInitialKernel.proof_of (hNorm : HistoryNormalisation.Stmt)
    (hJoint : HistoryJointLaw.Stmt) : HistoryInitialKernel.Stmt := by
  intro n hn t C Q c₀ cPath hC hc₀ hcPath R hR _ _ hg d hp hs hstep Z U μ
  have hn0 : 0 < n := by omega
  have hb : d.b ≠ 0 := by
    have := hp.positive.2.1
    positivity
  have hw := weighted_of_normalisation hNorm hn hC hc₀ hcPath hR hp hs
  have hpass := initial_pass_nonneg hstep
  have hin := initial_inWeight hstep hb
  -- the input and its normalizer
  have hZ₀ : ∫ r, d.inWeight r ∂d.area =
      ∫ q, Real.exp (-torusEnergy d.b q) ∂productUnif (Site R R) n := by
    rw [integral_area d hn0]
    exact integral_congr_ae (Filter.Eventually.of_forall hin)
  have hZ₀pos : 0 < ∫ r, d.inWeight r ∂d.area := hp.normalizer.2
  have hint : Integrable (fun q => Real.exp (-torusEnergy d.b q))
      (productUnif (Site R R) n) := by
    have := integrable_inWeight_spin d hn0 hp.normalizer.1
    simpa only [hin] using this
  have hfirst : d.input.map Prod.fst = torusLaw d.b R R n := by
    rw [input_map_fst d hn0]
    simp only [hin]
    rfl
  have homittedInput : d.omittedInputOn Set.univ ∅ = torusLaw d.b R R n := by
    have htorus := normalize_withDensity_ofReal hint (fun _ => (Real.exp_pos _).le)
      (hZ₀ ▸ hZ₀pos)
    change torusLaw d.b R R n = _ at htorus
    rw [htorus, ← hZ₀]
    unfold StepData.omittedInputOn StepData.omittedInput
    rw [Measure.restrict_univ, area_withDensity d hn0, map_fst_map_spinEquiv]
    congr 1
    funext q
    obtain ⟨-, -, hchart, -, -, henergy, hcut, -⟩ := hstep
    have hm : spinState q ∈ d.chart := by rw [hchart]; trivial
    have he : -d.b * d.energy (spinState q) = -torusEnergy d.b q := by
      rw [henergy]
      change -d.b * (torusEnergy d.b q / d.b) = _
      field_simp
    rw [ite_eq_left hm, he]
    simp only [hcut, Finset.notMem_empty, ite_false, Finset.prod_const_one, mul_one]
  -- the output marginal
  have houtput : ∀ D : Finset (Site R R), (d.area.withDensity fun r =>
        outDensity d (initialCutoffLabels D) {r | r.1 ∈ badOutput t D} r *
          ENNReal.ofReal (d.Z ∅ r)) =
      ((productUnif (Site R R) n).withDensity fun q => ENNReal.ofReal
        (omittedWeight t d.b U D q / ∫ r, d.inWeight r ∂d.area)).map spinEquiv := by
    intro D
    rw [area_withDensity d hn0]
    exact congrArg (fun F => ((productUnif (Site R R) n).withDensity F).map spinEquiv)
      (funext fun q => initial_density hstep hg hp hw D q)
  have hbadm : ∀ D : Finset (Site R R),
      MeasurableSet {r : State (Site R R) Empty n | r.1 ∈ badOutput t D} := by
    intro D
    have : {q : Config (Site R R) n | q ∈ badOutput t D} = ⋂ x ∈ D, {q | t.χ q x < 1} := by
      ext q; simp [badOutput]
    have hm : MeasurableSet {q : Config (Site R R) n | q ∈ badOutput t D} := by
      rw [this]
      exact Finset.measurableSet_biInter _ fun x _ =>
        measurableSet_lt (continuous_χ t x).measurable measurable_const
    exact measurable_fst hm
  have h0 : initialCutoffLabels (∅ : Finset (Site R R)) = ∅ := Finset.image_empty _
  have h1 : {r : State (Site R R) Empty n | r.1 ∈ badOutput t ∅} = Set.univ := by
    ext r; simp [badOutput]
  have hweight : omittedWeight t d.b U ∅ = compactWeight t d.b U :=
    funext (omittedWeight_empty hg hn hR d.b U)
  have hbase := houtput ∅
  rw [h0, h1, hweight] at hbase
  have hjoint : d.jointLaw =
      (((productUnif (Site R R) n).withDensity fun q => ENNReal.ofReal
        (compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)).map spinEquiv).bind
      (d.weights ∅).joint := by
    rw [jointLaw_eq_omittedJoint,
      omittedJoint_eq_bind hp hw hn0 hpass ∅ MeasurableSet.univ, hbase]
  have hmarg : d.jointLaw.map Prod.fst =
      ((productUnif (Site R R) n).withDensity fun q => ENNReal.ofReal
        (compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)).map spinEquiv := by
    rw [jointLaw_eq_omittedJoint,
      omittedJoint_map_fst hp hw hn0 hpass ∅ MeasurableSet.univ, hbase]
  -- the joint law has mass one, so the two normalizers agree
  have hmass : d.jointLaw Set.univ = 1 := by
    have := isProbabilityMeasure_torusLaw hn0 d.b R R
    have hinput : d.input Set.univ = 1 := by
      have := congrArg (fun m : Measure (Config (Site R R) n) => m Set.univ) hfirst
      simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        measure_univ] using this
    have hundo := (hJoint n hn C Q c₀ cPath hC hc₀ hcPath R hR (Site R R) Empty
      (InitialLabel R) d hp hs).2.2.1
    have hmeas : Measurable (fun z : State (Site R R) Empty n × d.Collection =>
        Collection.undo z.2 z.1) := by
      have heq : (fun z : State (Site R R) Empty n × d.Collection =>
          Collection.undo z.2 z.1) =
          fun z => spinEquiv (Function.uncurry (d.weights ∅).undo z) :=
        funext fun z => Prod.ext rfl (Subsingleton.elim _ _)
      rw [heq]
      exact spinEquiv.measurable.comp hw.undo
    rw [← hundo, Measure.map_apply hmeas MeasurableSet.univ] at hinput
    exact hinput
  have hZ : compactZ t d.b U = ∫ r, d.inWeight r ∂d.area := by
    have hnn : ∀ q, 0 ≤ compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area :=
      fun q => div_nonneg (compactWeight_nonneg t d.b U q) hZ₀pos.le
    have hmeas : Measurable (fun q => ENNReal.ofReal
        (compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)) := by
      have heq : (fun q => ENNReal.ofReal
          (compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)) = fun q =>
          outDensity d ∅ Set.univ (spinState q) *
            ENNReal.ofReal (d.Z ∅ (spinState q)) := by
        funext q
        have := initial_density hstep hg hp hw ∅ q
        rw [h0, h1] at this
        rw [this, ← hweight]
      rw [heq]
      have hZm : Measurable (d.Z ∅) := by
        have := hw.finite
        exact hw.measurable.stronglyMeasurable.integral_prod_right'.measurable
      exact ((measurable_outDensity hp ∅ MeasurableSet.univ).mul
        hZm.ennreal_ofReal).comp spinEquiv.measurable
    have hone : ∫⁻ q, ENNReal.ofReal
        (compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)
          ∂productUnif (Site R R) n = 1 := by
      have := congrArg (fun m : Measure (State (Site R R) Empty n) => m Set.univ) hmarg
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        hmass, spinEquiv.map_apply, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at this
      exact this.symm
    have := integrable_and_integral_of_lintegral_eq_one hnn hmeas hone
    rw [integral_div, div_eq_one_iff_eq hZ₀pos.ne'] at this
    exact this
  have hμ : ((productUnif (Site R R) n).withDensity fun q => ENNReal.ofReal
      (compactWeight t d.b U q / ∫ r, d.inWeight r ∂d.area)) = μ := by
    rw [← hZ]
    rfl
  have := hw.finite
  have hjm := measurable_joint (d.weights ∅) hw.measurable
  refine ⟨hfirst, homittedInput, ?_, ?_, fun D => ?_⟩
  · have hfst : (fun z : State (Site R R) Empty n × d.Collection => z.1.1) =
        Prod.fst ∘ Prod.fst := rfl
    rw [hfst, ← Measure.map_map measurable_fst measurable_fst, hmarg,
      map_fst_map_spinEquiv, hμ]
  · rw [hjoint, bind_map_equiv _ _ hjm, hμ]
    rfl
  · rw [omittedJoint_eq_bind hp hw hn0 hpass _ (hbadm D), houtput,
      bind_map_equiv _ _ hjm, ← hZ]
    rfl

end SigmaModel

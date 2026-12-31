module

public import SigmaModel.Statements.Cal.ReferenceSteps
public import SigmaModel.Proofs.Hist.EndKernels.Closed.HistoryTerminalKernel
public import SigmaModel.Proofs.Hist.JointLaw.Main
public import SigmaModel.Proofs.Gap.ChainReverse
public import SigmaModel.Proofs.Gap.ResamplePair.TerminalLaw
public import SigmaModel.Proofs.Hist.PartitionSmooth.Closed.HistoryPartitionSmooth

/-!
# Appended terminal histories (P2:L4573–4582, L4654)

The terminal guard puts the closed output support inside the history output domain.
Active histories therefore recover inputs in the preceding closed support.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReferenceDraws

open Cal Compact Hist HistEndKernels

noncomputable section

variable {R n : ℕ} [NeZero R] [LinearOrder (Bond R)]
  {t : Tests} {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {cut : PassProfile 1 2}
  {d : StepData (Site R R) Empty (Site R R) (Bond R) n}
  {C c₀ cPath : ℝ} {P : ℕ}

abbrev Field (R n : ℕ) := Config (Site R R) n

def historyPair (d : StepData (Site R R) Empty (Site R R) (Bond R) n) :
    Measure (Field R n × Field R n) :=
  d.jointLaw.map fun z => ((d.weights ∅).undo z.1 z.2, z.1.1)

def terminalOutput (d : StepData (Site R R) Empty (Site R R) (Bond R) n)
    (t : Tests) (U : Field R n → ℝ) (a₂ : ℝ) (cut : PassProfile 1 2) :
    Measure (Field R n) :=
  terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
    (fun e q => terminalPass t.mesh 8 a₂ cut q e) ∅

private theorem inWeight_eq (h : TerminalStep d t U a₂ cut)
    (r : State (Site R R) Empty n) : d.inWeight r = compactWeight t d.b U r.1 := by
  classical
  obtain ⟨-, -, hc, -, -, he, hcut, -⟩ := h
  have hm : r ∈ d.chart ↔ r.1 ∈ chart t.τ := by rw [hc]; rfl
  unfold StepData.inWeight compactWeight
  by_cases hr : r ∈ d.chart
  · rw [ite_eq_left hr, ite_eq_left (hm.mp hr), he _ hr, Fintype.prod_sum_type]
    simp [hcut, hr, spinEnergy]
  · rw [ite_eq_right hr, ite_eq_right (mt hm.mpr hr)]

private theorem recover_support {q : Field R n} (h : TerminalStep d t U a₂ cut)
    (hr : spinState q ∈ d.output)
    (hnorm : ∀ᵐ γ ∂d.π ∅ (spinState q), d.active ∅ (spinState q) γ)
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hm : Measurable (Function.uncurry (d.weights ∅).undo)) :
    (d.weights ∅).reverse (spinState q) (closure {v | 0 < compactWeight t d.b U v})ᶜ = 0 := by
  have hu : Measurable ((d.weights ∅).undo (spinState q)) :=
    hm.comp measurable_prodMk_left
  rw [HistoryWeights.reverse, Measure.map_apply hu isClosed_closure.measurableSet.compl]
  refine ae_iff.mp (hnorm.mono fun γ hγ => ?_)
  have hh := HistoryInverseSupport.undo_mem_inputSupport hp hs _ hr γ hγ
  exact map_mem_closure (f := Prod.fst) continuous_fst hh fun r hr' => by
    change 0 < d.inWeight r at hr'
    rwa [inWeight_eq h] at hr'

private theorem pair_swap (R₀ : Kernel (Field R n) (Field R n))
    [IsMarkovKernel R₀] (μ : Measure (Field R n)) [SFinite μ]
    (hw : IsFiniteMeasure (d.weights ∅).reference)
    (hm : Measurable (Function.uncurry (d.weights ∅).weight))
    (hu : Measurable (Function.uncurry (d.weights ∅).undo))
    (hJ : d.jointLaw = μ.bind (fun q => (d.weights ∅).joint (spinState q)))
    (hrev : ∀ᵐ q ∂μ, R₀ q = (d.weights ∅).reverse (spinState q)) :
    (historyPair d).map Prod.swap = μ ⊗ₘ R₀ := by
  have := hw
  have hpair : Measurable (fun z : State (Site R R) Empty n × d.Collection =>
      ((d.weights ∅).undo z.1 z.2, z.1.1)) :=
    hu.prodMk (measurable_fst.comp measurable_fst)
  have hjm : Measurable (fun q => (d.weights ∅).joint (spinState q)) :=
    (HistEndKernels.measurable_joint (d.weights ∅) hm).comp GapChainReverse.measurable_spinState
  unfold historyPair
  rw [Measure.map_map measurable_swap hpair, hJ]
  ext B hB
  rw [Measure.map_apply (measurable_swap.comp hpair) hB,
    Measure.bind_apply (measurable_swap.comp hpair hB) hjm.aemeasurable,
    Measure.compProd_apply hB]
  refine lintegral_congr_ae (hrev.mono fun q hq => ?_)
  have hsec : Measurable (fun x : Field R n => (q,x)) := measurable_prodMk_left
  have huq : Measurable ((d.weights ∅).undo (spinState q)) :=
    hu.comp measurable_prodMk_left
  dsimp only
  rw [hq, HistoryWeights.reverse, Measure.map_apply huq (hsec hB), HistoryWeights.joint,
    Measure.map_apply measurable_prodMk_left (measurable_swap.comp hpair hB)]
  rfl

/-- The appended history pair has the compact input, the terminal output and a Markov reverse
kernel agreeing with the history formula at all guarded fields. -/
theorem terminal_history (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hg : CutoffGuards (R := R) (n := n) t)
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (h : TerminalStep d t U a₂ cut) :
    IsProbabilityMeasure (historyPair d) ∧
    (historyPair d).map Prod.fst = compactLaw t d.b U ∧
    (historyPair d).map Prod.snd = terminalOutput d t U a₂ cut ∧
    ∃ K : Kernel (Field R n) (Field R n), IsMarkovKernel K ∧
      (historyPair d).map Prod.swap = terminalOutput d t U a₂ cut ⊗ₘ K ∧
      ∀ q, Ecut t.rate q < t.T →
        K q = (d.weights ∅).reverse (spinState q) ∧
        K q (closure {v | 0 < compactWeight t d.b U v})ᶜ = 0 := by
  obtain ⟨hC, -, hc₀, hcp⟩ := hp.positive
  have hterm := HistoryTerminalKernel.proof n hn t C P c₀ cPath hC hc₀ hcp R hR hg d hp hs
    U a₂ cut h
  have hj := HistoryJointLaw.proof n hn C P c₀ cPath hC hc₀ hcp R hR
    (Site R R) Empty (Bond R) d hp hs
  have hrun := HistoryRunLaw.proof n hn C P c₀ cPath hC hc₀ hcp R hR
    (Site R R) Empty (Bond R) d hp hs ∅
  obtain ⟨hf, -, hm, hu, -, hactive⟩ := HistoryNormalisation.proof n hn C P c₀ cPath
    hC hc₀ hcp R hR (Site R R) Empty (Bond R) d hp hs ∅ MeasurableSet.empty
  have hpair : Measurable (fun z : State (Site R R) Empty n × d.Collection =>
      ((d.weights ∅).undo z.1 z.2, z.1.1)) :=
    hu.prodMk (measurable_fst.comp measurable_fst)
  have := hrun.1
  have : IsProbabilityMeasure d.jointLaw := by
    rw [← hj.1]
    exact (Measure.isProbabilityMeasure_map_iff hrun.2.2.2.1.aemeasurable).mpr inferInstance
  have hJ : IsProbabilityMeasure (historyPair d) :=
    (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
  have hleft : (historyPair d).map Prod.fst = compactLaw t d.b U := by
    rw [historyPair, Measure.map_map measurable_fst hpair, ← hterm.1, ← hj.2.2.1]
    have hu' : Measurable (fun z : State (Site R R) Empty n × d.Collection =>
        Collection.undo z.2 z.1) := by
      have he : (fun z : State (Site R R) Empty n × d.Collection =>
          Collection.undo z.2 z.1) = spinEquiv ∘ Function.uncurry (d.weights ∅).undo :=
        funext fun z => Prod.ext rfl (Subsingleton.elim _ _)
      rw [he]
      exact spinEquiv.measurable.comp hu
    rw [Measure.map_map measurable_fst hu']
    rfl
  have hright : (historyPair d).map Prod.snd = terminalOutput d t U a₂ cut := by
    rw [historyPair, Measure.map_map measurable_snd hpair]
    exact hterm.2.2.1
  let μ := terminalOutput d t U a₂ cut
  have : IsProbabilityMeasure μ := by
    rw [show μ = (historyPair d).map Prod.snd from hright.symm]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hJ
  have hout (q : Field R n) (hq : Ecut t.rate q < t.T) : spinState q ∈ d.output := by
    rw [h.2.2.2.2.1]
    exact hq
  have hchart : ∀ q ∈ chart t.τ, spinState q ∈ d.chart := by
    intro q hq
    rw [h.2.2.1]
    exact hq
  obtain ⟨K, hK, hrev⟩ := GapChainReverse.exists_endpoint HistoryNormalisation.proof
    hn hR d hp hs t.τ hchart
  have hμ : ∀ᵐ q ∂μ, q ∈ chart t.τ := by
    rw [← show (historyPair d).map Prod.snd = μ from hright, historyPair,
      Measure.map_map measurable_snd hpair]
    refine (ae_map_iff (measurable_snd.comp hpair).aemeasurable
      (p := fun q => q ∈ chart t.τ) (CompactLaws.isOpen_chart t.τ).measurableSet).mpr ?_
    exact hj.2.1.mono fun z hz => by
      have he := hp.domains.2.2.2.2.2 hz.1
      rwa [h.2.2.1] at he
  refine ⟨hJ, hleft, hright, K, hK, pair_swap K μ hf hm hu ?_ (hμ.mono hrev), ?_⟩
  · rw [jointLaw_eq_omittedJoint]
    exact (hterm.2.2.2 ∅).symm
  · intro q hq
    have ho := hout q hq
    have hqc := hp.domains.2.2.2.2.2 ho
    have hq' : q ∈ chart t.τ := by rwa [h.2.2.1] at hqc
    rw [hrev q hq']
    exact ⟨rfl, recover_support h ho (hactive _ hqc).2.2.2 hp hs hu⟩

omit [NeZero R] [LinearOrder (Bond R)] in
/-- A positive terminal test imposes the corresponding closed chord bound. -/
theorem outputAdmissible_of_pass_ne {K : ℕ} (ha : 8 ≤ a₂) (hK : 0 < K)
    (q : Field R n) (h : ∀ e : Bond R, terminalPass K 8 a₂ cut q e ≠ 0) :
    outputAdmissible (K := K) a₂ q := by
  intro e
  let scale : ℝ := if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis K R
    then 8 else a₂
  have hscale : 0 < scale := by dsimp [scale]; split_ifs <;> linarith
  have hcut : ¬ 2 ≤ (K : ℝ) * chord q e / scale := fun he => h e (cut.zero _ he)
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  change chord q e ≤ 2 * scale / (K : ℝ)
  rw [le_div_iff₀ hk, mul_comm (chord q e)]
  exact ((div_lt_iff₀ hscale).mp (lt_of_not_ge hcut)).le

omit [LinearOrder (Bond R)] in
private theorem compactZ_pos (hprob : IsProbabilityMeasure (compactLaw t d.b U)) :
    0 < compactZ t d.b U := by
  by_contra! hnonpos
  have hz : compactLaw t d.b U = 0 := by
    unfold compactLaw
    have he (q : Field R n) :
        ENNReal.ofReal (compactWeight t d.b U q / compactZ t d.b U) = 0 :=
      ENNReal.ofReal_eq_zero.mpr
        (div_nonpos_of_nonneg_of_nonpos (compactWeight_nonneg t d.b U q) hnonpos)
    simp [he]
  rw [hz] at hprob
  exact zero_ne_one hprob.measure_univ

/-- An everywhere measurable energy that agrees with the literal terminal energy on the chart. -/
def samplingEnergy (d : StepData (Site R R) Empty (Site R R) (Bond R) n) (q : Field R n) : ℝ :=
  d.b * d.energy (spinState q) - Real.log (d.Z ∅ (spinState q))

/-- The energy extension is bounded on the closed sampler region, where it agrees with
the literal terminal energy. -/
theorem samplingEnergy_facts (hn : 3 ≤ n) (hR : 3 ≤ R)
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (h : TerminalStep d t U a₂ cut)
    (hguard : ∀ q : Field R n, outputAdmissible (K := t.mesh) a₂ q → q ∈ chart t.τ) :
    Measurable (samplingEnergy d) ∧
    (∃ B, ∀ q, outputAdmissible (K := t.mesh) a₂ q → |samplingEnergy d q| ≤ B) ∧
    (∀ q ∈ chart t.τ,
      samplingEnergy d q = terminalEnergy t d.b U (fun v => d.Z ∅ (spinState v)) q) ∧
    ∀ q ∈ chart t.τ, 0 < d.Z ∅ (spinState q) := by
  obtain ⟨hC, -, hc₀, hcp⟩ := hp.positive
  obtain ⟨hf, -, hm, -, -, hnZ⟩ := HistoryNormalisation.proof n hn C P c₀ cPath
    hC hc₀ hcp R hR (Site R R) Empty (Bond R) d hp hs ∅ MeasurableSet.empty
  have hZ := (HistoryPartitionSmooth.proof n hn C P c₀ cPath hC hc₀ hcp R hR
    (Site R R) Empty (Bond R) d hp hs).1 ∅ MeasurableSet.empty
  have hmaps : Set.MapsTo (spinState : Field R n → _) (chart t.τ) d.chart :=
    fun q hq => h.2.2.1.symm ▸ hq
  have hpos (q : Field R n) (hq : q ∈ chart t.τ) : 0 < d.Z ∅ (spinState q) :=
    zero_lt_one.trans_le (hnZ _ (hmaps hq)).2.1
  have hspin : Continuous (spinState : Field R n → _) :=
    continuous_id.prodMk (continuous_pi fun e => e.elim)
  have hzm : Measurable (d.Z ∅) := by
    have := hf
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hcm : ContinuousOn (samplingEnergy d) (chart t.τ) := by
    have h1 := (HistObsTests.continuousOn_of_smoothOn hp.energy.2).comp hspin.continuousOn hmaps
    have h2 := (HistObsTests.continuousOn_of_smoothOn hZ.1).comp hspin.continuousOn hmaps
    exact (h1.const_mul _).sub (h2.log fun q hq => (hpos q hq).ne')
  have hclosed := GapResamplePair.outputAdmissible_closed (R := R) (K := t.mesh) (n := n) a₂
  refine ⟨((hp.energy.1.comp hspin.measurable).const_mul _).sub (hzm.comp hspin.measurable).log,
    hclosed.isCompact.exists_bound_of_continuousOn (hcm.mono hguard), ?_, hpos⟩
  intro q hq
  unfold samplingEnergy terminalEnergy
  rw [h.2.2.2.2.2.1 _ (hmaps hq)]
  rfl

/-- On a guarded mesh, normalizing the sampler density gives the terminal history marginal. -/
theorem samplingEnergy_output (ha : 8 ≤ a₂) (hK : 0 < t.mesh)
    (hguard : ∀ q : Field R n, outputAdmissible (K := t.mesh) a₂ q →
      q ∈ chart t.τ ∧ Ecut t.rate q < t.T)
    (he : ∀ q ∈ chart t.τ,
      samplingEnergy d q = terminalEnergy t d.b U (fun v => d.Z ∅ (spinState v)) q)
    (hZ : ∀ q ∈ chart t.τ, 0 < d.Z ∅ (spinState q))
    (hin : IsProbabilityMeasure (compactLaw t d.b U))
    (hout : IsProbabilityMeasure (terminalOutput d t U a₂ cut)) :
    spinOutputLaw t.mesh (samplingEnergy d) a₂ cut = terminalOutput d t U a₂ cut := by
  classical
  have hC := compactZ_pos (d := d) hin
  let w : Field R n → ℝ := fun q =>
    if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
      Real.exp (-d.b * (U q + t.V q)) * d.Z ∅ (spinState q) *
        (∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e) / compactZ t d.b U else 0
  have hd : terminalOutput d t U a₂ cut =
      (productUnif (Site R R) n).withDensity (fun q => ENNReal.ofReal (w q)) := by
    simp [terminalOutput, terminalLaw, w]
  have hraw (q : Field R n) :
      Real.exp (-samplingEnergy d q) * (∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e) =
        compactZ t d.b U * w q := by
    by_cases hpass : ∀ e : Bond R, terminalPass t.mesh 8 a₂ cut q e ≠ 0
    · have hq := hguard q (outputAdmissible_of_pass_ne ha hK q hpass)
      rw [he q hq.1, terminalEnergy, neg_sub, sub_eq_add_neg, Real.exp_add,
        Real.exp_log (hZ q hq.1)]
      dsimp only [w]
      rw [ite_eq_left hq]
      field_simp
    · push Not at hpass
      obtain ⟨e, he'⟩ := hpass
      have hz : (∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) he'
      simp [w, hz]
  unfold spinOutputLaw
  have hh : ((productUnif (Site R R) n).withDensity fun q =>
      ENNReal.ofReal (Real.exp (-samplingEnergy d q) *
        ∏ e : Bond R, terminalPass t.mesh 8 a₂ cut q e)) =
      ENNReal.ofReal (compactZ t d.b U) • terminalOutput d t U a₂ cut := by
    simp_rw [hraw, ENNReal.ofReal_mul hC.le]
    rw [hd]
    exact withDensity_smul' _ _ ENNReal.ofReal_ne_top
  rw [hh, Bg.LawTower.normalize_smul _ (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  simp [normalize]

end

end SigmaModel.CalReferenceDraws

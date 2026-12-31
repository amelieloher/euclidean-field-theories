module

public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.EndKernels.Omitted

/-!
# HistoryTerminalKernel (P2:L1885–1890)

The terminal input is the compact law, its density being the literal compact weight. The
output and the retained reverse laws carry the incoming compact normalizer. Open input:
HistoryNormalisation.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.CompactLaws
open scoped ENNReal

namespace SigmaModel.HistEndKernels

variable {R n : ℕ} [NeZero R]

section Terminal

variable [LinearOrder (Bond R)] {d : StepData (Site R R) Empty (Site R R) (Bond R) n}
  {t : Tests} {U : Config (Site R R) n → ℝ} {a₂ : ℝ} {f : PassProfile 1 2}

private theorem terminal_inWeight (h : TerminalStep d t U a₂ f) (q : Config (Site R R) n) :
    d.inWeight (spinState q) = compactWeight t d.b U q := by
  obtain ⟨-, -, hchart, -, -, henergy, hcut, -⟩ := h
  have hmem : spinState q ∈ d.chart ↔ q ∈ chart t.τ := by rw [hchart]; rfl
  unfold StepData.inWeight compactWeight
  by_cases hq : q ∈ chart t.τ
  · have hm := hmem.mpr hq
    rw [ite_eq_left hm, ite_eq_left hq, henergy _ hm, Fintype.prod_sum_type,
      prod_noObservation, mul_one]
    exact congrArg _ (Finset.prod_congr rfl fun x _ => hcut x _ hm)
  · rw [ite_eq_right (mt hmem.mp hq), ite_eq_right hq]

private theorem terminal_normalizer (h : TerminalStep d t U a₂ f) (hn : 0 < n) :
    ∫ r, d.inWeight r ∂d.area = compactZ t d.b U := by
  rw [integral_area d hn]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => terminal_inWeight h q)

private theorem terminal_running (h : TerminalStep d t U a₂ f) (ht : 0 < t.T)
    {r : State (Site R R) Empty n} (hr : r ∈ d.output) : r ∈ d.running := by
  obtain ⟨-, -, -, hrun, hout, -⟩ := h
  rw [hout] at hr
  have hr' : Ecut t.rate r.1 < t.T := hr
  rw [hrun]
  change Ecut t.rate r.1 ≤ 6 * t.T
  linarith

private theorem terminal_pass_nonneg (h : TerminalStep d t U a₂ f) (ht : 0 < t.T) :
    ∀ r ∈ d.output, ∀ j, 0 ≤ (d.rules j).pass r := by
  intro r hr j
  have hrun := terminal_running h ht hr
  obtain ⟨-, -, -, -, -, -, -, hpass⟩ := h
  rw [hpass j r hrun]
  exact (f.bounds _).1

/-- The output marginal density with omitted labels is that of the terminal law. -/
private theorem terminal_density {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}
    (h : TerminalStep d t U a₂ f) (ht : 0 < t.T) (hn : 0 < n)
    (hp : RuleProperties d C P c₀ cPath) (hw : Weighted d) (D : Finset (Bond R))
    (q : Config (Site R R) n) [Decidable (q ∈ chart t.τ ∧ Ecut t.rate q < t.T)] :
    outDensity d D Set.univ (spinState q) * ENNReal.ofReal (d.Z ∅ (spinState q)) =
      ENNReal.ofReal (if q ∈ chart t.τ ∧ Ecut t.rate q < t.T then
        Real.exp (-d.b * (U q + t.V q)) * d.Z ∅ (spinState q) *
          (∏ e ∈ Finset.univ \ D, terminalPass t.mesh 8 a₂ f q e) / compactZ t d.b U
      else 0) := by
  have hZ₀ := terminal_normalizer h hn
  have hrun := @terminal_running R n _ _ d t U a₂ f h ht (spinState q)
  obtain ⟨-, -, hchart, -, hout, henergy, -, hpass⟩ := h
  have hmem : spinState q ∈ d.output ∩ Set.univ ↔ Ecut t.rate q < t.T := by
    rw [Set.inter_univ, hout]; rfl
  unfold outDensity
  by_cases hq : Ecut t.rate q < t.T
  · have hm := hmem.mpr hq
    have hdc : spinState q ∈ d.chart := hp.domains.2.2.2.2.2 hm.1
    have hc : q ∈ chart t.τ := by rw [hchart] at hdc; exact hdc
    have hprod (s : Finset (Bond R)) : (∏ j ∈ s, (d.rules j).pass (spinState q)) =
        ∏ e ∈ s, terminalPass t.mesh 8 a₂ f q e :=
      Finset.prod_congr rfl fun e _ => hpass e _ (hrun hm.1)
    have hZ : 0 ≤ d.Z ∅ (spinState q) := le_trans zero_le_one (hw.one_le _ hdc)
    rw [ite_eq_left hm, ite_eq_left ⟨hc, hq⟩, ← ENNReal.ofReal_mul' hZ, hprod,
      henergy _ hdc, hZ₀]
    change ENNReal.ofReal (Real.exp (-d.b * (U q + t.V q)) * _ / _ * _) = _
    congr 1
    rw [div_mul_eq_mul_div, mul_right_comm]
    congr!
  · rw [ite_eq_right (mt hmem.mp hq), ite_eq_right fun h => hq h.2, ENNReal.ofReal_zero,
      zero_mul]

private theorem terminal_input (h : TerminalStep d t U a₂ f) (hn : 0 < n)
    {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hp : RuleProperties d C P c₀ cPath) :
    d.input.map Prod.fst = compactLaw t d.b U := by
  have hw : (fun q => d.inWeight (spinState q)) = compactWeight t d.b U :=
    funext (terminal_inWeight h)
  have hi := integrable_inWeight_spin d hn hp.normalizer.1
  rw [hw] at hi
  have hpos := hp.normalizer.2
  rw [terminal_normalizer h hn] at hpos
  rw [input_map_fst d hn]
  simp only [terminal_inWeight h]
  exact normalize_withDensity_ofReal hi (compactWeight_nonneg t d.b U) hpos

private theorem terminal_omittedInput (h : TerminalStep d t U a₂ f) (hn : 0 < n)
    (D : Finset (Site R R)) :
    d.omittedInputOn {q | Ecut t.rate q < 8 * t.T} D = omittedLaw t d.b U D := by
  classical
  have hZ₀ := terminal_normalizer h hn
  obtain ⟨-, -, hchart, -, -, henergy, hcut, -⟩ := h
  have hE : MeasurableSet {q : Config (Site R R) n | Ecut t.rate q < 8 * t.T} :=
    (isOpen_ecut_lt _ _).measurableSet
  unfold StepData.omittedInputOn StepData.omittedInput
  rw [area_withDensity d hn, map_fst_map_spinEquiv, restrict_withDensity hE,
    ← withDensity_indicator hE]
  unfold omittedLaw
  congr 1
  funext q
  have hmem : spinState q ∈ d.chart ↔ q ∈ chart t.τ := by rw [hchart]; rfl
  unfold omittedWeight
  by_cases hq : Ecut t.rate q < 8 * t.T
  · rw [Set.indicator_of_mem (show q ∈ {q | Ecut t.rate q < 8 * t.T} from hq)]
    by_cases hc : q ∈ chart t.τ
    · have hm := hmem.mpr hc
      have hprod : (∏ x, if x ∈ D then
            (if d.cutoff (Sum.inl x) (spinState q) < 1 then (1 : ℝ) else 0)
          else d.cutoff (Sum.inl x) (spinState q)) =
          ∏ x, if x ∈ D then (if t.χ q x < 1 then (1 : ℝ) else 0) else t.χ q x :=
        Finset.prod_congr rfl fun x _ => by rw [hcut x _ hm]; rfl
      rw [ite_eq_left hm, ite_eq_left ⟨hc, hq⟩, henergy _ hm, hprod, prod_noObservation,
        mul_one, hZ₀]
      rfl
    · rw [ite_eq_right (mt hmem.mp hc), ite_eq_right fun h => hc h.1, zero_div]
  · rw [Set.indicator_of_notMem (show q ∉ {q | Ecut t.rate q < 8 * t.T} from hq),
      ite_eq_right fun h => hq h.2, zero_div, ENNReal.ofReal_zero]

end Terminal

end SigmaModel.HistEndKernels

namespace SigmaModel

open HistEndKernels

/-- Terminal compact output with the incoming compact normalizer (P2:L1887–1890). -/
theorem HistoryTerminalKernel.proof_of (hNorm : HistoryNormalisation.Stmt) :
    HistoryTerminalKernel.Stmt := by
  intro n hn t C Q c₀ cPath hC hc₀ hcPath R hR _ _ hg d hp hs U a₂ f hstep Z μ
  have hn0 : 0 < n := by omega
  have ht : 0 < t.T := hg.1.2.2.2.2.2.2.2.1
  have hw := weighted_of_normalisation hNorm hn hC hc₀ hcPath hR hp hs
  have hpass := terminal_pass_nonneg hstep ht
  have houtput : ∀ D : Finset (Bond R), (d.area.withDensity fun r =>
      outDensity d D Set.univ r * ENNReal.ofReal (d.Z ∅ r)) = (μ D).map spinEquiv := by
    intro D
    classical
    rw [area_withDensity d hn0]
    exact congrArg (fun F => ((productUnif (Site R R) n).withDensity F).map spinEquiv)
      (funext fun q => terminal_density hstep ht hn0 hp hw D q)
  refine ⟨terminal_input hstep hn0 hp, terminal_omittedInput hstep hn0, ?_, fun D => ?_⟩
  · have hfst : (fun z : State (Site R R) Empty n × d.Collection => z.1.1) =
        Prod.fst ∘ Prod.fst := rfl
    rw [hfst, ← Measure.map_map measurable_fst measurable_fst, jointLaw_eq_omittedJoint,
      omittedJoint_map_fst hp hw hn0 hpass ∅ MeasurableSet.univ, houtput,
      map_fst_map_spinEquiv]
  · have := hw.finite
    rw [omittedJoint_eq_bind hp hw hn0 hpass D MeasurableSet.univ, houtput,
      bind_map_equiv _ _ (measurable_joint _ hw.measurable)]
    rfl

end SigmaModel

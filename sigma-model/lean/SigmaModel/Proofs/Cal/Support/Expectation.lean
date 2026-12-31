module

public import SigmaModel.Proofs.Cal.Support.SmoothDense
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.PartitionSmooth.Proof

/-!
# The reverse expectation of one history step

For one step of the history construction, the literal reverse measure is a probability on the
chart, it is carried by every closed set which contains the input support, its expectations of
bounded continuous functions are measurable in the endpoint, and on the output domain they are
continuous. These are the facts behind `CalReverseStepSupport` and `CalReverseCutoffSupport`,
P2:L4654.
-/

public section

namespace SigmaModel.CalReverseSupport

open MeasureTheory Set Compact Hist CompactMinimumTools
open scoped ENNReal Topology

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- The reverse expectation of a test of the reconstructed spins, at one endpoint. -/
@[expose] noncomputable def expectation (d : StepData X Y (Site R R) J n) (f : Config X n → ℝ)
    (r : State X Y n) : ℝ :=
  ∫ γ, f ((d.weights ∅).undo r γ) ∂d.π ∅ r

/-- The general hypotheses on one step. -/
structure Admitted (d : StepData X Y (Site R R) J n) : Prop where
  three_le : 3 ≤ n
  side : 3 ≤ R
  rule : ∃ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), RuleProperties d C P c₀ cPath ∧ RuleSmooth d C P

variable {d : StepData X Y (Site R R) J n}

private theorem normalised (h : Admitted d) :
    IsFiniteMeasure (d.weights ∅).reference ∧
      Measurable (Function.uncurry (d.weights ∅).weight) ∧
      Measurable (Function.uncurry (d.weights ∅).undo) ∧
      ∀ r ∈ d.chart, IsProbabilityMeasure (d.π ∅ r) ∧ (∀ᵐ γ ∂d.π ∅ r, d.active ∅ r γ) ∧
        1 ≤ d.Z ∅ r := by
  classical
  obtain ⟨C, P, c₀, cPath, hp, hs⟩ := h.rule
  have hN := HistoryNormalisation.proof n h.three_le C P c₀ cPath hp.positive.1
    hp.positive.2.2.1 hp.positive.2.2.2 R h.side X Y J d hp hs ∅ MeasurableSet.empty
  exact ⟨hN.1, hN.2.2.1, hN.2.2.2.1, fun r hr =>
    ⟨(hN.2.2.2.2.2 r hr).2.2.1, (hN.2.2.2.2.2 r hr).2.2.2, (hN.2.2.2.2.2 r hr).2.1⟩⟩

theorem measurable_undo (h : Admitted d) (r : State X Y n) :
    Measurable ((d.weights ∅).undo r) :=
  (normalised h).2.2.1.comp measurable_prodMk_left

theorem isProbabilityMeasure_reverse (h : Admitted d) {r : State X Y n} (hr : r ∈ d.chart) :
    IsProbabilityMeasure ((d.weights ∅).reverse r) := by
  have : IsProbabilityMeasure ((d.weights ∅).law r) := ((normalised h).2.2.2 r hr).1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_undo h r).aemeasurable).2 this

theorem integral_reverse (h : Admitted d) (f : Config X n → ℝ) (hf : Continuous f)
    (r : State X Y n) : ∫ q, f q ∂(d.weights ∅).reverse r = expectation d f r :=
  integral_map (measurable_undo h r).aemeasurable hf.measurable.aestronglyMeasurable

theorem abs_expectation_le (h : Admitted d) (f : Config X n → ℝ) {B : ℝ} (hf : ∀ q, |f q| ≤ B)
    {r : State X Y n} (hr : r ∈ d.chart) : |expectation d f r| ≤ B := by
  have : IsProbabilityMeasure (d.π ∅ r) := ((normalised h).2.2.2 r hr).1
  have h1 := norm_integral_le_of_norm_le_const (μ := d.π ∅ r) (C := B)
    (f := fun γ => f ((d.weights ∅).undo r γ))
    (Filter.Eventually.of_forall fun γ => hf _)
  rwa [probReal_univ, mul_one] at h1

/-- The reverse expectation is measurable in the endpoint, on all endpoints. -/
theorem measurable_expectation (h : Admitted d) (f : Config X n → ℝ) (hf : Measurable f) :
    Measurable (expectation d f) := by
  obtain ⟨hfin, hw, hu, -⟩ := normalised h
  have := hfin
  have hZ : Measurable (d.weights ∅).Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hdens : Measurable fun p : State X Y n × d.Collection =>
      ENNReal.ofReal ((d.weights ∅).weight p.1 p.2 / (d.weights ∅).Z p.1) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  have heq : expectation d f = fun r => ∫ γ,
      (ENNReal.ofReal ((d.weights ∅).weight r γ / (d.weights ∅).Z r)).toReal *
        f ((d.weights ∅).undo r γ) ∂(d.weights ∅).reference := by
    funext r
    have hr : Measurable fun γ : d.Collection =>
        ENNReal.ofReal ((d.weights ∅).weight r γ / (d.weights ∅).Z r) :=
      hdens.comp measurable_prodMk_left
    exact integral_withDensity_eq_integral_toReal_smul hr
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  rw [heq]
  exact (hdens.ennreal_toReal.mul (hf.comp hu)).stronglyMeasurable.integral_prod_right'.measurable

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A function of the state which is smooth on a domain is continuous on it. -/
private theorem continuousOn_of_smoothOn {g : State X Y n → ℝ} {D : Set (State X Y n)}
    (hg : Hist.SmoothOn g D) : ContinuousOn g D := by
  have hj : Continuous (joinState : State X Y n → Config (X ⊕ Y) n) := by
    refine continuous_pi fun k => ?_
    cases k with
    | inl x => exact (continuous_apply x).comp continuous_fst
    | inr y => exact (continuous_apply y).comp continuous_snd
  have hc : Continuous fun r : State X Y n => fun z => (joinState r z : Amb n) :=
    continuous_pi fun z => continuous_subtype_val.comp ((continuous_apply z).comp hj)
  refine (hg.continuousOn.comp hc.continuousOn fun r hr => ?_).congr fun r _ => ?_
  · exact chart_ambient_coe _ (show joinState r ∈ splitState ⁻¹' D from hr)
  · exact (normalizedExtension_coe (g ∘ splitState) (joinState r)).symm

private theorem continuousOn_expectation_smooth (h : Admitted d) (f : Config X n → ℝ)
    (hf : Continuous f)
    (hfs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart Set.univ)) :
    ContinuousOn (expectation d f) d.output := by
  obtain ⟨C, P, c₀, cPath, hp, hs⟩ := h.rule
  have hsm := HistoryPartitionSmooth.proof_of HistoryInverseSupport.proof
    HistoryNormalisation.proof n h.three_le C P c₀ cPath hp.positive.1 hp.positive.2.2.1
    hp.positive.2.2.2 R h.side X Y J d hp hs
  exact continuousOn_of_smoothOn
    (hsm.2 f Set.univ hf.measurable isOpen_univ (Set.subset_univ _) hfs)

/-- On the output domain the reverse expectation of a continuous test is continuous. -/
theorem continuousOn_expectation (h : Admitted d) (f : Config X n → ℝ) (hf : Continuous f) :
    ContinuousOn (expectation d f) d.output := by
  obtain ⟨C, P, c₀, cPath, hp, -⟩ := h.rule
  have hout : d.output ⊆ d.chart := hp.domains.2.2.2.2.2
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨g, hg, hgs, hgf⟩ := exists_smooth_uniform_approx f hf (half_pos hε)
  refine ⟨expectation d g, continuousOn_expectation_smooth h g hg hgs, fun r hr => hεu ?_⟩
  have : IsProbabilityMeasure (d.π ∅ r) := ((normalised h).2.2.2 r (hout hr)).1
  have hint (k : Config X n → ℝ) (hk : Continuous k) :
      Integrable (fun γ => k ((d.weights ∅).undo r γ)) (d.π ∅ r) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
    exact Integrable.of_bound (hk.measurable.comp (measurable_undo h r)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun γ => hB _ (Set.mem_univ _))
  have hsub : expectation d f r - expectation d g r =
      expectation d (fun q => f q - g q) r := (integral_sub (hint f hf) (hint g hg)).symm
  have hle := abs_expectation_le h (fun q => f q - g q) (B := ε / 2)
    (fun q => by rw [abs_sub_comm]; exact hgf q) (hout hr)
  rw [← hsub] at hle
  rw [Real.dist_eq]
  exact hle.trans_lt (half_lt_self hε)

/-- The reverse measure at an output endpoint is carried by every closed set of fine fields which
contains the fields of positive input weight. -/
theorem reverse_compl_eq_zero (h : Admitted d) {r : State X Y n} (hr : r ∈ d.output)
    {S : Set (Config X n)} (hS : IsClosed S) (hin : ∀ z, 0 < d.inWeight z → z.1 ∈ S) :
    (d.weights ∅).reverse r Sᶜ = 0 := by
  obtain ⟨C, P, c₀, cPath, hp, hs⟩ := h.rule
  have hactive := ((normalised h).2.2.2 r (hp.domains.2.2.2.2.2 hr)).2.1
  rw [HistoryWeights.reverse, Measure.map_apply (measurable_undo h r) hS.measurableSet.compl]
  have key : ∀ᵐ γ ∂(d.weights ∅).law r, (d.weights ∅).undo r γ ∈ S := ?_
  · exact ae_iff.mp key
  filter_upwards [show ∀ᵐ γ ∂(d.weights ∅).law r, d.active ∅ r γ from hactive] with γ hγ
  have hmem : Collection.undo γ r ∈ closure {z | 0 < d.inWeight z} :=
    HistoryInverseSupport.undo_mem_inputSupport hp hs r hr γ hγ
  exact closure_minimal (s := {z | 0 < d.inWeight z}) (t := Prod.fst ⁻¹' S) hin
    (hS.preimage continuous_fst) hmem

end SigmaModel.CalReverseSupport

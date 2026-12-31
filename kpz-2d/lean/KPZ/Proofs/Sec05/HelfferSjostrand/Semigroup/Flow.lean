module

import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Law
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import KPZ.Statements.Foundations.HeightDerivative
public import KPZ.Proofs.Sec05.HelfferSjostrand.Semigroup.Height
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSolvesPartExistence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The flow and its tangent in the supremum topology

The height and its directional tangent along (2.2) provide the integrands in the
differentiated expectation of (2.4).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal KPZ.Foundations.SemigroupDerivative

namespace KPZ.Foundations.SemigroupDerivative

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- The flow with its values in the space of periodic heights. -/
public abbrev state (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (t : ℝ) (g : PeriodicHeight l) (ω : Ω) : PeriodicHeight l :=
  toPeriodic l (flow η d v ξ 0 t g.1.toContinuousMap ω)

/-- The derivative of the flow with respect to the initial periodic height. -/
public abbrev tangent (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (t : ℝ) (g : PeriodicHeight l) (ω : Ω) : PeriodicHeight l →L[ℝ] PeriodicHeight l :=
  flowTangent η d v ξ 0 t g.1.toContinuousMap ω

/-- The standing hypotheses for (2.2) are `0 < d`, `v ≥ 0`, `d ≤ l < ∞`, and `ξ` a regular white
noise under `P`. -/
public structure Parameters (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (P : Measure Ω) : Prop where
  cutoff_pos : 0 < d
  strength_nonneg : 0 ≤ v
  cutoff_le : ENNReal.ofReal d ≤ l
  period_lt_top : l < ⊤
  noise : IsRegularWhiteNoise l ξ P

variable (b : Parameters η d v ξ P)

include b in
omit [IsProbabilityMeasure P] in
public theorem Parameters.period_pos : 0 < l :=
  (ENNReal.ofReal_pos.mpr b.cutoff_pos).trans_le b.cutoff_le

include b in
/-- The flow is measurable at every deterministic initial height. -/
private theorem Parameters.measurable_flow {t : ℝ} (ht : 0 ≤ t) (h : Height) :
    Measurable (flow η d v ξ 0 t h) :=
  flow_section_measurable b.cutoff_pos b.strength_nonneg b.cutoff_le b.period_lt_top b.noise ht h

include b in
/-- The flow from a periodic height stays periodic almost surely. -/
public theorem Parameters.ae_periodic {t : ℝ} (ht : 0 ≤ t) {h : Height}
    (hh : IsPeriodic l h) : ∀ᵐ ω ∂P, IsPeriodic l (flow η d v ξ 0 t h ω) :=
  ((flowBasic η d v l b.cutoff_pos b.strength_nonneg b.cutoff_le b.period_lt_top
    Ω P ξ b.noise 0 t ht).2.2.1).mono fun _ hw => (hw h hh).1

include b in
public theorem Parameters.measurable_state {t : ℝ} (ht : 0 ≤ t) (g : PeriodicHeight l) :
    Measurable (state η d v ξ t g) :=
  (measurable_toPeriodic b.period_pos b.period_lt_top).comp (b.measurable_flow ht _)

include b in
public theorem Parameters.ae_tangent (h2 : FlowTangent.Stmt) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ g : PeriodicHeight l,
      HasFDerivAt (fun z => state η d v ξ t z ω) (tangent η d v ξ t g ω) g ∧
        ‖tangent η d v ξ t g ω‖ ≤ 1 ∧ ∀ z : PeriodicHeight l,
          ‖tangent η d v ξ t z ω - tangent η d v ξ t g ω‖ ≤ 2 * ‖z - g‖ := by
  filter_upwards [(h2 η d v l b.cutoff_pos b.strength_nonneg b.cutoff_le b.period_lt_top
    Ω P ξ b.noise 0 t ht).1] with ω hω
  intro g
  obtain ⟨hd, hn, hL, _⟩ := hω _ g.isPeriodic
  have hcoe (z : PeriodicHeight l) : toPeriodic l z.1.toContinuousMap = z :=
    PeriodicHeight.toPeriodic_coe z
  exact ⟨by simpa only [hcoe] using hd, hn,
    fun z => by simpa only [hcoe] using hL _ z.isPeriodic⟩

include b in
/-- At fixed time, the supremum distance contracts pathwise. -/
public theorem Parameters.ae_contract (h2 : FlowTangent.Stmt) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ g z : PeriodicHeight l,
        ‖state η d v ξ t z ω - state η d v ξ t g ω‖ ≤ ‖z - g‖ := by
  filter_upwards [b.ae_tangent h2 ht] with ω hw g z
  have hc : Convex ℝ (univ : Set (PeriodicHeight l)) := convex_univ
  simpa only [one_mul] using
    hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hw x).1.hasFDerivWithinAt) (fun x _ => (hw x).2.1) (mem_univ g) (mem_univ z)

private def shifted (g a : PeriodicHeight l) : Height :=
  ⟨fun x => g.1 x + Real.log (a.1 x + (‖a‖ + 1)), g.1.continuous.add
    ((a.1.continuous.add continuous_const).log fun x => by
      have ha := (abs_le.mp (PeriodicHeight.abs_apply_le_norm a x)).1
      change a.1 x + (‖a‖ + 1) ≠ 0
      linarith)⟩

private theorem shifted_periodic (g a : PeriodicHeight l) : IsPeriodic l (shifted g a) := by
  intro z hz x
  change g.1 (x + z) + Real.log (a.1 (x + z) + (‖a‖ + 1)) = _
  rw [g.isPeriodic z hz x, a.isPeriodic z hz x]
  rfl

private def tangentReadout (c : ℝ) (h k : Height) : Height :=
  (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp (k - h) - ContinuousMap.const Plane c

private theorem tangentReadout_continuous (c : ℝ) :
    Continuous (fun p : Height × Height => tangentReadout c p.1 p.2) :=
  ((ContinuousMap.continuous_postcomp _).comp
    (continuous_snd.sub continuous_fst)).sub continuous_const

include b in
private theorem ae_tangent_readout (h2 : FlowTangent.Stmt) {t : ℝ} (ht : 0 ≤ t)
    (g a : PeriodicHeight l) :
    ∀ᵐ ω ∂P, (tangent η d v ξ t g ω a).1.toContinuousMap =
      tangentReadout (‖a‖ + 1) (flow η d v ξ 0 t g.1.toContinuousMap ω)
        (flow η d v ξ 0 t (shifted g a) ω) := by
  filter_upwards [(h2 η d v l b.cutoff_pos b.strength_nonneg b.cutoff_le b.period_lt_top
    Ω P ξ b.noise 0 t ht).1] with ω hw
  have hv := (hw _ g.isPeriodic).2.2.2 a (‖a‖ + 1) (shifted g a)
    (fun x => by
      have ha := (abs_le.mp (PeriodicHeight.abs_apply_le_norm a x)).1
      linarith) (fun _ => rfl)
  ext x
  exact eq_sub_of_add_eq (hv x)

include b in
/-- A tangent evaluated on a direction is a measurable random periodic height. -/
public theorem Parameters.aestronglyMeasurable_tangent (h2 : FlowTangent.Stmt)
    {t : ℝ} (ht : 0 ≤ t) (g a : PeriodicHeight l) :
    AEStronglyMeasurable (fun ω => tangent η d v ξ t g ω a) P := by
  let : SecondCountableTopology (PeriodicHeight l) :=
    (closedEmbedding_height b.period_pos b.period_lt_top).isEmbedding.secondCountableTopology
  have hm := (measurable_toPeriodic b.period_pos b.period_lt_top).comp
    ((tangentReadout_continuous (‖a‖ + 1)).measurable.comp
      ((b.measurable_flow ht g.1.toContinuousMap).prodMk
        (b.measurable_flow ht (shifted g a))))
  apply hm.aestronglyMeasurable.congr
  filter_upwards [ae_tangent_readout b h2 ht g a] with ω hw
  change toPeriodic l (tangentReadout (‖a‖ + 1) _ _) = _
  rw [← hw]
  exact PeriodicHeight.toPeriodic_coe (tangent η d v ξ t g ω a)

include b in
private theorem ae_flow_seq {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, 0 ≤ r i) (hl : Tendsto r atTop (𝓝 t)) (h : Height) (hh : IsPeriodic l h) :
    ∀ᵐ ω ∂P, Tendsto (fun i => flow η d v ξ 0 (r i) h ω) atTop
      (𝓝 (flow η d v ξ 0 t h ω)) := by
  have hind : Indep (MeasurableSpace.comap (fun _ : Ω => h) inferInstance)
      (noiseSigma ξ (Ici (0 : ℝ) ×ˢ univ)) P := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  obtain ⟨H, hH, he, _⟩ := flowSolves_partExistence η d v l b.cutoff_pos
    b.strength_nonneg b.cutoff_le b.period_lt_top Ω P ξ b.noise 0 (fun _ => h)
    measurable_const (ae_of_all _ fun _ => hh) hind
  filter_upwards [hH.continuousOn, he t ht, ae_all_iff.mpr (fun i => he (r i) (hr i))]
    with ω hc hω hωr
  rw [← hω]
  apply ((hc t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hl, Eventually.of_forall hr⟩)).congr
  exact hωr

include b in
/-- Time sequences converge almost surely in the periodic space at a fixed initial height. -/
public theorem Parameters.ae_state_seq {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hr : ∀ i, 0 ≤ r i) (hl : Tendsto r atTop (𝓝 t)) (g : PeriodicHeight l) :
    ∀ᵐ ω ∂P, Tendsto (fun i => state η d v ξ (r i) g ω) atTop
      (𝓝 (state η d v ξ t g ω)) := by
  have hp (s : ℝ) (hs : 0 ≤ s) :
      ∀ᵐ ω ∂P, IsPeriodic l (flow η d v ξ 0 s g.1.toContinuousMap ω) :=
    b.ae_periodic hs g.isPeriodic
  filter_upwards [ae_flow_seq b ht hr hl _ g.isPeriodic, hp t ht,
    ae_all_iff.mpr fun i => hp (r i) (hr i)] with ω hw hpt hpr
  exact tendsto_toPeriodic b.period_pos b.period_lt_top hw (Eventually.of_forall hpr) hpt

include b in
/-- Time sequences of the tangent converge almost surely on each fixed direction. -/
public theorem Parameters.ae_tangent_seq (h2 : FlowTangent.Stmt)
    {r : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i, 0 ≤ r i)
    (hl : Tendsto r atTop (𝓝 t)) (g a : PeriodicHeight l) :
    ∀ᵐ ω ∂P, Tendsto (fun i => tangent η d v ξ (r i) g ω a) atTop
      (𝓝 (tangent η d v ξ t g ω a)) := by
  filter_upwards [ae_flow_seq b ht hr hl _ g.isPeriodic,
    ae_flow_seq b ht hr hl _ (shifted_periodic g a), ae_tangent_readout b h2 ht g a,
    ae_all_iff.mpr fun i => ae_tangent_readout b h2 (hr i) g a] with ω hu hv hJ hJs
  apply (closedEmbedding_height b.period_pos b.period_lt_top).isEmbedding.tendsto_nhds_iff.mpr
  rw [hJ]
  exact ((tangentReadout_continuous (‖a‖ + 1)).continuousAt.tendsto.comp
    (hu.prodMk_nhds hv)).congr fun i => (hJs i).symm

end KPZ.Foundations.SemigroupDerivative

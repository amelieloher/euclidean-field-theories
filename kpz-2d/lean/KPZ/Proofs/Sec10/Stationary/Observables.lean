module

public import KPZ.Proofs.Sec10.Stationary.Profiles
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Mixing
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! Stationary laws for the spatial suprema, and their fixed-period moment seed
for the bootstrap in Step 1 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped ENNReal

namespace KPZ.StationaryProof

open Foundations

/-- The spatial supremum of Proposition 10.4 in the extended nonnegative reals. -/
@[expose] public def weightedOsc (r : ℝ) (y : Plane) (h : Height) : ℝ≥0∞ :=
  heightSup id (heightWeight r y) y h

/-- The supremum over one disk in the bootstrap. -/
@[expose] public def diskOsc (r : ℝ) (y : Plane) (h : Height) : ℝ≥0∞ :=
  heightSup (fun x : closedBall (0 : Plane) r => y + x.1) (fun _ => 1) y h

public theorem weightedOsc_point {r : ℝ} (hr : 0 < r) (y : Plane) {h : Height}
    (hfin : weightedOsc r y h ≠ ⊤) (x : Plane) :
    |smoothedHeight 1 h x - smoothedHeight 1 h y| ≤
      (weightedOsc r y h).toReal * heightWeight r y x :=
  heightSup_point (x := id)
    (fun z => zero_lt_one.trans_le (heightWeight_one_le hr y z)) y h hfin x

public theorem diskOsc_point {r : ℝ} (y : Plane) {h : Height}
    (hfin : diskOsc r y h ≠ ⊤) {x : Plane} (hx : ‖x - y‖ ≤ r) :
    |smoothedHeight 1 h x - smoothedHeight 1 h y| ≤ (diskOsc r y h).toReal := by
  let z : closedBall (0 : Plane) r := ⟨x - y, by rwa [mem_closedBall, dist_zero_right]⟩
  have hh := heightSup_point (x := fun x : closedBall (0 : Plane) r => y + x.1)
    (w := fun _ => 1) (fun _ => zero_lt_one) y h hfin z
  simpa only [z, add_sub_cancel, mul_one, diskOsc] using hh

public theorem diskOsc_le {r : ℝ} (y : Plane) (h : Height) {B : ℝ}
    (hB : ∀ x : Plane, ‖x - y‖ ≤ r → |smoothedHeight 1 h x - smoothedHeight 1 h y| ≤ B) :
    diskOsc r y h ≤ ENNReal.ofReal B := by
  refine iSup_le fun z => ENNReal.ofReal_le_ofReal ?_
  have hz : ‖(z : Plane)‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using z.2
  simpa only [div_one] using hB (y + z.1) (by rwa [add_sub_cancel_left])

public theorem aemeasurable_weightedOsc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Height} (hH : Measurable H) {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) {r : ℝ} (hr : 0 < r) (y : Plane) :
    AEMeasurable (weightedOsc r y ∘ H) P :=
  aemeasurable_heightSup hH hl hlt hper continuous_id (continuous_heightWeight r y)
    (fun x => zero_lt_one.trans_le (heightWeight_one_le hr y x)) y

public theorem aemeasurable_diskOsc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Height} (hH : Measurable H) {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) (r : ℝ) (y : Plane) :
    AEMeasurable (diskOsc r y ∘ H) P :=
  aemeasurable_heightSup hH hl hlt hper (continuous_const.add continuous_subtype_val)
    continuous_const (fun _ => zero_lt_one) y

public theorem uniform_periodic_seed {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : Height, IsPeriodic l h → ∀ r y, 0 < r →
      diskOsc r y h ≤ ENNReal.ofReal B ∧ weightedOsc r y h ≤ ENNReal.ofReal B := by
  obtain ⟨C, c, _, hmix⟩ := smoothedHeightMixing l hl hlt
  refine ⟨max 0 C * Real.exp (-c * 1), by positivity, ?_⟩
  intro h hh r y hr
  have he (x : Plane) : |smoothedHeight 1 h x - smoothedHeight 1 h y| ≤ max 0 C * Real.exp (-c * 1) :=
    (hmix 1 le_rfl h hh x y).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  refine ⟨diskOsc_le y h fun x _ => he x, iSup_le fun x => ENNReal.ofReal_le_ofReal ?_⟩
  exact (div_le_self (abs_nonneg _) (heightWeight_one_le hr y x)).trans (he x)

public theorem ofReal_toReal_profile {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ≥0∞} (hF : ∀ᵐ ω ∂P, F ω ≠ ⊤) (p : ℝ≥0∞) :
    eLpNorm F p P = eLpNorm (fun ω => (F ω).toReal) p P := by
  calc
    _ = eLpNorm (ENNReal.ofReal ∘ fun ω => (F ω).toReal) p P :=
      eLpNorm_congr_ae (hF.mono fun ω hω => (ENNReal.ofReal_toReal hω).symm)
    _ = _ := eLpNorm_ofReal _ (ae_of_all _ fun _ => ENNReal.toReal_nonneg)

public theorem profiles_time_law {η : Mollifier} {l : ℝ≥0∞} {d v t : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ) (ht : 0 < t)
    {H : Ω → Height} (hH : Measurable H) (hmap : P.map H = μ)
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici 0 ×ˢ univ)) P) :
    let V := fun ω => flow η d v ξ 0 t (H ω) ω
    Measurable V ∧ (∀ᵐ ω ∂P, IsPeriodic l (V ω)) ∧ P.map (center l ∘ V) = μ := by
  let V := fun ω => flow η d v ξ 0 t (H ω) ω
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hs := StationaryProof.start_support hl hlt hμ hH hmap
  have hflow := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.le
  refine ⟨StationaryProof.measurable_random_flow hd hv hdl hξ ht.le hH, ?_,
    hμ.2.2 Ω P ξ hξ H hH hmap hind t ht⟩
  filter_upwards [hflow.2.2.1, hs] with ω hω hsω using (hω _ hsω.1).1

public theorem profile_lp_time {ι Ω : Type} [TopologicalSpace ι] [SeparableSpace ι]
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure Height} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {V : Ω → Height} (hV : Measurable V)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (V ω)) (hmap : P.map (center l ∘ V) = μ)
    (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h) {x : ι → Plane} {w : ι → ℝ} (hx : Continuous x)
    (hw : Continuous w) (hwp : ∀ i, 0 < w i) (y : Plane) (p : ℝ≥0∞) :
    eLpNorm (heightSup x w y ∘ V) p P = eLpNorm (heightSup x w y) p μ := by
  have hm := aemeasurable_heightSup measurable_id hl hlt hμ hx hw hwp y
  have hc : Measurable (center l ∘ V) := (StationaryProof.measurable_center hl hlt).comp hV
  have hp : MeasurePreserving (center l ∘ V) P μ := ⟨hc, hmap⟩
  rw [← eLpNorm_comp_measurePreserving (by exact hm.aestronglyMeasurable) hp]
  apply eLpNorm_congr_ae
  filter_upwards [hper] with ω hω
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := V ω) hω
  exact (heightSup_center x w y (fun z => (le_abs_self _).trans (hC z))).symm

public theorem diskOsc_lp_translate {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) (r : ℝ) (y : Plane) (p : ℝ≥0∞) :
    eLpNorm (diskOsc r y) p μ = eLpNorm (diskOsc r 0) p μ := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := aemeasurable_diskOsc measurable_id hl hlt (hμ.2.1.mono fun _ h => h.1) r 0
  change AEMeasurable (diskOsc r 0) μ at hm
  have hp : MeasurePreserving (Energy.translateHeight y) μ μ :=
    ⟨Energy.measurable_translateHeight y,
      Energy.map_translateHeight stationaryInvariance hd hv hdl hlt hμ y⟩
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp]
  apply congrArg (fun f : Height → ℝ≥0∞ => eLpNorm f p μ)
  ext h
  simp only [Function.comp_apply, diskOsc, heightSup_translate, zero_add, add_zero]

end KPZ.StationaryProof

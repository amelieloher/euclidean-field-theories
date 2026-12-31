module

public import KPZ.Proofs.Sec05.Interval.Stationarity
public import KPZ.Proofs.Sec05.Interval.Moments
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Measurable observables along the stationary flow

The estimates at each time in Steps 3 and 4 of the proof of Proposition 5.15 are applied to
the smoothing time remaining in the backward evolution.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

public theorem measurable_flow_observable (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (S : ℝ) {F : Measure Plane → ℝ≥0∞}
    (hF : Measurable (fun q : ℝ × Height => F (maximiser q.1 q.2 0))) :
    Measurable (fun q : ℝ × (Height × Ω) => F (maximiser (S-max 0 q.1)
      (flow η d v ξ 0 (max 0 q.1) q.2.1 q.2.2) 0)) := by
  let e (q : ℝ × (Height × Ω)) : (ℝ × Height) × Ω := ((q.1,q.2.1),q.2.2)
  have he : Measurable e :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let U (q : (ℝ × Height) × Ω) := flow η d v ξ 0 (max 0 q.1.1) q.1.2 q.2
  have hf : Measurable U := Foundations.measurable_valueFlow (η := η) (ξ := ξ)
    hd hv hdl hξ.toIsWhiteNoise
  let z (q : ℝ × (Height × Ω)) := (S-max 0 q.1, U (e q))
  have hz : Measurable z :=
    (measurable_const.sub (measurable_const.max measurable_fst)).prodMk (hf.comp he)
  change Measurable ((fun q : ℝ × Height => F (maximiser q.1 q.2 0)) ∘ z)
  exact hF.comp hz

public theorem measurable_flow_value (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (S : ℝ) :
    Measurable (fun q : ℝ × (Height × Ω) =>
      valueAlong η d v ξ S (max 0 q.1) q.2.1 0 q.2.2) := by
  let e (q : ℝ × (Height × Ω)) : (ℝ × Height) × Ω := ((q.1,q.2.1),q.2.2)
  have he : Measurable e :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  let U (q : (ℝ × Height) × Ω) := valueAlong η d v ξ S (max 0 q.1.1) q.1.2 0 q.2
  have hu : Measurable U := Foundations.measurable_valueAt (η := η) (ξ := ξ)
    hd hv hdl hξ.toIsWhiteNoise S 0
  change Measurable (U ∘ e)
  exact hu.comp he

public theorem ae_periodic_flow (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {h : Height} (hh : IsPeriodic l h) (T : ℝ) :
    ∀ᵐ q ∂(volume.restrict (Ioo 0 T)).prod P,
      IsPeriodic l (flow η d v ξ 0 (max 0 q.1) h q.2) := by
  have hf := Foundations.measurable_valueFlow (η := η) hd hv hdl hξ.toIsWhiteNoise
  have hm : Measurable (fun q : ℝ × Ω => flow η d v ξ 0 (max 0 q.1) h q.2) :=
    hf.comp ((measurable_fst.prodMk (measurable_const (a := h))).prodMk measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae (hm (Foundations.Tools.measurableSet_isPeriodic l))).2
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 T) measurableSet_Ioo] with t ht
  have hflow := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1.le).2.2.1
  filter_upwards [hflow] with ω hω
  simpa only [max_eq_right ht.1.le] using (hω h hh).1

public theorem norm_flow_observable (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) [IsProbabilityMeasure P]
    (hξ : IsRegularWhiteNoise l ξ P) {r t : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    {F : Measure Plane → ℝ≥0∞}
    (hF : Measurable (fun h : Height => F (maximiser r h 0))) (p : ℝ) :
    eLpNorm' (fun q : Height × Ω => F (maximiser r (flow η d v ξ 0 t q.1 q.2) 0))
        p (μ.prod P) = eLpNorm' (fun h : Height => F (maximiser r h 0)) p μ := by
  have he := stationary_moment (F := F) (p := p) hd hv hdl hlt hμ hξ ht hr hF
  simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using
    congrArg (fun z : ℝ≥0∞ => z ^ (1/p)) he

/-- At fixed coupling the cutoff defect vanishes when the reference multiplier equals the original. -/
public theorem comparisonDefect_small {D : ℝ} (hD : D < 2*d) (n : ℕ) (A : Measure Plane) :
    comparisonDefect η d v l D n A = 0 := by
  simp only [comparisonDefect, multiplierChange, referenceMultiplier, show ¬ 2*d ≤ D from not_le.mpr hD,
    ite_false, torusPotential, sub_self, mul_zero, integral_zero, enorm_zero]
  exact bot_unique (iSup_le fun _ => iSup_le fun _ => le_rfl)

public theorem defect_norm_initial (hl : 0 < l) (hlt : l < ⊤) {r : ℝ} (hr : 0 < r)
    (hμ : IsStationaryLaw η d v l μ) {D : ℝ} (n : ℕ) {F : Measure Plane → ℝ≥0∞}
    (hEq : ∀ A : Measure Plane, IsFiniteMeasure A → F A = comparisonDefect η d v l D n A)
    (p : ℝ) :
    eLpNorm' (fun h : Height => F (maximiser r h 0)) p μ =
      eLpNorm' (fun h : Height => comparisonDefect η d v l D n (maximiser r h 0)) p μ := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hμ.2.1] with h hh
  have := (Foundations.smoothedHeightCalculus _
    (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := _) hh.1) _ hr).1 0
  rw [hEq _ inferInstance]

public theorem measurable_energy_observable (hd : 0 < d) (hl : 0 < l) :
    Measurable (fun q : ℝ × Height =>
      ENNReal.ofReal (pairing η d v l (maximiser q.1 q.2 0) (maximiser q.1 q.2 0))) :=
  ((Foundations.maximiserMeasurable.2.2.1 η d v l hd hl).comp
    (measurable_id.prodMk (measurable_const (a := ((0 : Plane), (0 : Plane)))))).ennreal_ofReal

public theorem energy_norm_initial (r p : ℝ) (hp : 0 ≤ p) :
    eLpNorm' (fun h : Height =>
      ENNReal.ofReal (pairing η d v l (maximiser r h 0) (maximiser r h 0))) p μ ≤
    eLpNorm' (fun h : Height => pairing η d v l (maximiser r h 0) (maximiser r h 0)) p μ := by
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Real.enorm_eq_ofReal_abs]
  exact ENNReal.rpow_le_rpow (lintegral_mono fun _ =>
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_abs_self _)) hp) (by positivity)

end KPZ.Interval

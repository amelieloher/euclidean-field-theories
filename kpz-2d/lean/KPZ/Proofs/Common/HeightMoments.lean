module

public import KPZ.Defs.StationaryLaw
public import KPZ.Defs.Growth
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup

/-! Square integrability of the smoothed height at fixed parameters.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Foundations

public theorem measurable_smooth_at (b : ℝ) (x : Plane) :
    Measurable fun h : Height => smoothedHeight b h x :=
  maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

private theorem abs_smooth_le_osc {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) (hm : cellMean l h = 0) {b : ℝ} (hb : 0 < b)
    (x : Plane) : |smoothedHeight b h x| ≤ osc h := by
  have hh' (y : Plane) : |h y| ≤ osc h := by
    have hc := Tools.abs_center_le_osc hl hlt hh y
    change |h y - cellMean l h| ≤ osc h at hc
    simpa only [hm, sub_zero] using hc
  have hmass := (HeightHeat.heatAverage_bounds hb
    ((Real.continuous_exp.comp h.continuous).measurable)
    (fun y => Real.exp_le_exp.mpr (abs_le.mp (hh' y)).1)
    (fun y => Real.exp_le_exp.mpr (abs_le.mp (hh' y)).2) x)
  change Real.exp (-(osc h)) ≤ (∫ y, heatKernel b (x - y) * Real.exp (h y)) ∧
    (∫ y, heatKernel b (x - y) * Real.exp (h y)) ≤ Real.exp (osc h) at hmass
  have hpos := (Real.exp_pos _).trans_le hmass.1
  unfold smoothedHeight
  exact abs_le.mpr ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hmass.1,
    by simpa only [Real.log_exp] using Real.log_le_log hpos hmass.2⟩

private theorem osc_memLp {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ} {μ : Measure Height}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) : MemLp (fun h : Height => osc h) 2 μ := by
  obtain ⟨C, hC⟩ := stationaryMoments η d l hd hdl hlt 0 2 v (by norm_num)
  have he : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (2 * osc h)) ∂μ) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    simpa using (hC v hv le_rfl μ hμ).2
  apply (memLp_two_iff_integrable_sq Tools.measurable_osc.aestronglyMeasurable).2
  refine ⟨(Tools.measurable_osc.pow_const 2).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt _ he
  apply lintegral_mono_ae
  filter_upwards [hμ.2.1] with h hh
  change ‖osc h ^ 2‖ₑ ≤ ENNReal.ofReal (Real.exp (2 * osc h))
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have ho : 0 ≤ osc h := (abs_nonneg _).trans (Tools.abs_center_le_osc hl hlt hh.1 0)
  have hle : osc h ≤ Real.exp (osc h) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [two_mul, Real.exp_add, ← pow_two]
  exact pow_le_pow_left₀ ho hle 2

public theorem initial_smooth_memLp {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    {μ : Measure Height} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) {b : ℝ} (hb : 0 < b)
    (x : Plane) : MemLp (fun h : Height => smoothedHeight b h x) 2 μ := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  refine (osc_memLp hd hv hdl hlt hμ).mono' (measurable_smooth_at b x).aestronglyMeasurable ?_
  filter_upwards [hμ.2.1] with h hh
  simpa only [Real.norm_eq_abs] using abs_smooth_le_osc hl hlt hh.1 hh.2 hb x

public theorem future_memLp {η : Mollifier} {l : ℝ≥0∞} {d v b t m : ℝ}
    {μ : Measure Height} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ)
    (x : Plane)
    (h : MemLp (fun q : Height × Ω =>
      smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - m)
      2 (μ.prod P)) :
    MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x)
      2 (μ.prod P) := by
  let : IsProbabilityMeasure μ := hμ.1
  have h₀ := (initial_smooth_memLp hd hv hdl hlt hμ (by norm_num : (0 : ℝ) < 1)
    x).comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := P))
  convert (h.add (memLp_const m)).add h₀ using 1
  ext q
  simp only [Pi.add_apply, Function.comp_apply]
  ring

end KPZ

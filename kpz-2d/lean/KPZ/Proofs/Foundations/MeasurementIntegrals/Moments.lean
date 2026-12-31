module

public import KPZ.Statements.Foundations.MeasurementIntegrals
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.Value.MomentEstimates
import KPZ.Proofs.Foundations.Flow.Value.Path
import KPZ.Proofs.Foundations.Flow.Adapted.PathFunctionalMoments
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Sec05.Value.Stationary

/-!
Square moments on finite observation windows.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.MeasurementProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem fixed_initial_value_bound (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {p : ℕ} (hp : 1 ≤ p) {T : ℝ} (hT : 0 ≤ T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ S : ℝ, t < S → ∀ h : Height, IsPeriodic l h → ∀ x : Plane,
      eLpNorm (fun ω => valueAlong η d v ξ S t h x ω) p P ≤ ENNReal.ofReal B := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C, hC⟩ := pathFunctionalMoments η d v l hd hv hdl 0 p T (by exact_mod_cast hp) hT
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B + B, add_nonneg hB hB, ?_⟩
  intro t ht S hTS h hh x
  by_cases ht0 : t = 0
  · subst t
    have hz : (fun ω => valueAlong η d v ξ S 0 h x ω) = (0 : Ω → ℝ) := by
      funext ω
      have he : evolve η d v ξ 0 0 h ω = (h : Plane → ℝ) := by funext y; simp [evolve]
      have hflow : flow η d v ξ 0 0 h ω = h := by
        rw [flow, he]
        exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))
      simp [valueAlong, hflow]
    rw [hz, eLpNorm_zero]
    exact zero_le
  have ht' := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let μ := Value.endpointBridge S h x
  let hμ : IsProbabilityMeasure μ :=
    Value.endpointBridge_probability (ht.1.trans_lt hTS) hl hlt hh x
  let M := massAt η d v ξ t μ
  obtain ⟨_, hC₁, hC₂, _⟩ := (hC Ω P ξ hξ.toIsWhiteNoise 0 t le_rfl ht.1 ht.2).2 μ hμ
  have hEq : ∀ᵐ ω ∂P, M ω = Real.exp (valueAlong η d v ξ S t h x ω) := by
    filter_upwards [Value.weightedEndpoint (η := η) flowMass hd hv hdl hlt hξ ht'
      hTS hh x, (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht.1).2.2.1]
      with ω hω hper
    let := Value.periodicMaximiser_probability (sub_pos.mpr hTS) hl hlt
      (hper h hh).1 x
    have hw := Value.measurable_valueWeight (η := η) hd hv hl hξ.toIsWhiteNoise t ω
    have hi := Value.endpointIntegral hw (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      hω (f := fun _ => 1) measurable_const
    simpa [M, massAt] using hi
  let f (ω : Ω) : (ℝ × Height) × Ω := ((t, h), ω)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hV' := (measurable_valueAt (η := η) hd hv hdl hξ.toIsWhiteNoise S x).comp hf
  have hV : Measurable (fun ω => valueAlong η d v ξ S t h x ω) := by
    change Measurable (fun ω => valueAlong η d v ξ S (max 0 t) h x ω) at hV'
    rwa [max_eq_right ht.1] at hV'
  simp only [ENNReal.ofReal_natCast] at hC₁ hC₂
  have hsum : eLpNorm (fun ω => M ω + (M ω)⁻¹) p P ≤ ENNReal.ofReal (B + B) := by
    have htri := eLpNorm_add_le (f := M) (g := fun ω => (M ω)⁻¹)
      (μ := P) (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p)
    simp only [Pi.add_def] at htri
    rw [ENNReal.ofReal_add hB hB]
    exact htri.trans (add_le_add (hC₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (hC₂.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  apply le_trans (eLpNorm_mono_ae hV.aestronglyMeasurable ?_) hsum
  filter_upwards [hEq] with ω hω
  have hpM : 0 < M ω := hω ▸ Real.exp_pos _
  have hb := KPZ.abs_log_le_add_inv hpM
  rw [hω, Real.log_exp] at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg hpM.le (inv_nonneg.mpr hpM.le)), hω]
  exact hb

/-- The second moments of the smoothed height are bounded on a fixed time window. -/
public theorem point_moments (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ Icc 0 T, ∀ y : Plane,
      let f := fun z : Height × Ω => smoothedHeight b (flow η d v ξ 0 t z.1 z.2) y
      MemLp f 2 (μ.prod P) ∧ eLpNorm f 2 (μ.prod P) ≤ C := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨K, hK⟩ := stationaryMoments η d l hd hdl hlt 0 2 v (by norm_num)
  have he : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (2 * osc h)) ∂μ) ≤
      ENNReal.ofReal K := by
    simpa using (hK v hv le_rfl μ hμ).2
  have ho : MemLp (fun h : Height => osc h) 2 μ := by
    apply memLp_iff.mpr
    suffices h : eLpNorm (fun h : Height => osc h) 2 μ ^ 2 < ∞ by
      simpa only [ENNReal.pow_lt_top_iff, OfNat.ofNat_ne_zero, or_false] using h
    have hpow : (∫⁻ h : Height, ENNReal.ofReal (‖osc h‖ ^ 2) ∂μ) =
        eLpNorm (fun h : Height => osc h) 2 μ ^ 2 :=
      KPZ.lintegral_norm_pow_eq_eLpNorm (p := 2)
        Tools.measurable_osc.aestronglyMeasurable (by decide)
    rw [← hpow]
    exact (lintegral_mono_ae (μ := μ) (g := fun h => ENNReal.ofReal (Real.exp (2 * osc h))) (by
      filter_upwards [hμ.2.1] with h hh
      have hn : 0 ≤ osc h := (abs_nonneg _).trans (Tools.abs_center_le_osc hl hlt hh.1 0)
      rw [Real.norm_of_nonneg hn]
      apply ENNReal.ofReal_le_ofReal
      have hle : osc h ≤ Real.exp (osc h) := (le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)
      rw [two_mul, Real.exp_add, pow_two]
      exact mul_le_mul hle hle hn (Real.exp_pos _).le)).trans_lt (he.trans_lt ENNReal.ofReal_lt_top)

  obtain ⟨B, _, hBound⟩ := fixed_initial_value_bound (η := η) hd hv hdl hlt hξ
    (p := 2) (by decide) hT
  -- The path-mass bound is independent of the endpoint.
  refine ⟨ENNReal.ofReal B + eLpNorm (fun h : Height => osc h) 2 μ,
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ho.eLpNorm_lt_top⟩, ?_⟩
  intro t ht y
  let f (z : Height × Ω) := smoothedHeight b (flow η d v ξ 0 t z.1 z.2) y
  let g (z : Height × Ω) := smoothedHeight (t + b) z.1 y
  have hf : Measurable f := maximiserMeasurable.1.comp
    ((measurable_const.prodMk (StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht.1)).prodMk
      measurable_const)
  have hg : Measurable g := maximiserMeasurable.1.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_const)
  have hdiff : eLpNorm (f - g) 2 (μ.prod P) ≤ ENNReal.ofReal B := by
    apply KPZ.product_moment_bound (p := 2) (hf.sub hg) (by decide)
    filter_upwards [hμ.2.1] with h hh
    simpa [f, g, valueAlong, add_sub_cancel_left] using hBound t ht (t + b) (by linarith) h hh.1 y
  have hgBound : eLpNorm g 2 (μ.prod P) ≤ eLpNorm (fun h : Height => osc h) 2 μ := by
    rw [← eLpNorm_comp_measurePreserving (p := 2) ho.aestronglyMeasurable
      (measurePreserving_fst (μ := μ) (ν := P))]
    exact eLpNorm_mono_ae hg.aestronglyMeasurable (by
      filter_upwards [(measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hμ.2.1]
        with z hz
      have hz' : IsPeriodic l z.1 ∧ cellMean l z.1 = 0 := hz
      have hab (x : Plane) : |z.1 x| ≤ osc z.1 := by
        simpa [center, hz'.2] using Tools.abs_center_le_osc hl hlt hz'.1 x
      exact (KPZ.ValueProof.smoothed_abs_le (by linarith [ht.1]) hab y).trans
        (le_abs_self (osc z.1)))
  have hsum : f - g + g = f := sub_add_cancel _ _
  have hbnd := eLpNorm_add_le (μ := μ.prod P) (f := f - g) (g := g)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [hsum] at hbnd
  have h := hbnd.trans (add_le_add hdiff hgBound)
  exact ⟨memLp_iff.mpr (h.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ho.eLpNorm_lt_top⟩)), h⟩

/-- A uniform second-moment bound gives a second moment for the cell average. -/
public theorem cell_average_memLp {E : Type} [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {f : E × Plane → ℝ} (hf : Measurable f)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (h : ∀ y, MemLp (fun z => f (z, y)) 2 ν ∧ eLpNorm (fun z => f (z, y)) 2 ν ≤ C) :
    MemLp (fun z => cellMean l (fun y => f (z, y))) 2 ν := by
  let L := l.toReal
  have hL : 0 < L := ENNReal.toReal_pos hl.ne' hlt.ne
  have hvol : volume (cell l) = l ^ 2 := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
    rw [Tools.volume_cell hL, ENNReal.ofReal_toReal hlt.ne]
  let ρ : Measure Plane := (l ^ 2)⁻¹ • volume.restrict (cell l)
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hvol]
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ hl.ne') (ENNReal.pow_ne_top hlt.ne)⟩
  let := hρ
  have hSq : Integrable (fun z => f z ^ 2) (ν.prod ρ) := by
    have hm := (hf.pow_const 2).aestronglyMeasurable (μ := ν.prod ρ)
    apply (integrable_prod_iff' hm).2
    refine ⟨ae_of_all _ fun y => (h y).1.integrable_sq, ?_⟩
    refine (integrable_const (C ^ 2).toReal).mono'
      ((hf.pow_const 2).norm.stronglyMeasurable.integral_prod_left' (μ := ν)).aestronglyMeasurable ?_
    apply ae_of_all
    intro y
    have hi := (h y).1.norm.integrable_sq
    have he := KPZ.lintegral_norm_pow_eq_eLpNorm (p := 2) (h y).1.aestronglyMeasurable
      (by decide)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => sq_nonneg _)] at he
    have hn : 0 ≤ ∫ z, ‖f (z, y)‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    simp only [norm_pow, Real.norm_of_nonneg hn]
    rw [← ENNReal.toReal_ofReal hn, he]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top hC.ne)
      (pow_le_pow_left' (h y).2 2)
  have hm : Measurable (fun z => ∫ y, f (z, y) ∂ρ) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable
  have he (z : E) : cellMean l (fun y => f (z, y)) = ∫ y, f (z, y) ∂ρ := by
    rw [cellMean, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, smul_eq_mul]
  simp_rw [he]
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine hSq.integral_prod_left.mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hSq.prod_right_ae] with z hz
  have hzi := ((memLp_two_iff_integrable_sq
    (hf.comp measurable_prodMk_left).aestronglyMeasurable).2 hz).integrable (by norm_num)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact ((show Even (2 : ℕ) by decide).convexOn_pow (𝕜 := ℝ)).map_integral_le (by fun_prop) isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hzi hz

end KPZ.Foundations.MeasurementProof

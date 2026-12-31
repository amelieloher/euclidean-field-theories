module

public import KPZ.Statements.Sec10.MeasurementReduction
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Closed.FoundationsFlowTransform
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Closed.FoundationsValueMoment
import KPZ.Proofs.Foundations.Flow.Weak.TimeMeasurable
import KPZ.Proofs.Foundations.Flow.Value.Path
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec05.Value.Cell
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Maps
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.HeightMoments
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.Moments

/-! Conditional covariance and the spatial average in Section 10.6. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations
namespace MeasurementReduction

variable {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

omit [MeasurableSpace Ω] in
public theorem flow_nonpos {t : ℝ} (ht : t ≤ 0) (h : Height) (ω : Ω) :
    flow η d v ξ 0 t h ω = h := by
  have he : evolve η d v ξ 0 t h ω = (h : Plane → ℝ) := by
    funext x
    exact ite_eq_right (not_lt.mpr ht)
  rw [flow, he]
  exact ContinuousMap.ext (congrFun (toHeight_of_continuous h.continuous))

omit [IsProbabilityMeasure P] in
public theorem measurable_smoothed_flow (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P) (b : ℝ) :
    Measurable (fun p : (ℝ × Height × Plane) × Ω =>
      smoothedHeight b (flow η d v ξ 0 p.1.1 p.1.2.1 p.2) p.1.2.2) := by
  have hm : Measurable (fun p : (ℝ × Height × Plane) × Ω =>
      flow η d v ξ 0 (max p.1.1 0) p.1.2.1 p.2) :=
    (flowWeak_measurable_clamped_flow η hd hv hdl hξ.measurable_uncurry 0).comp
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)
  have he (t : ℝ) (h : Height) (ω : Ω) :
      flow η d v ξ 0 (max t 0) h ω = flow η d v ξ 0 t h ω := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, flow_nonpos le_rfl, flow_nonpos ht]
    · rw [max_eq_left ht]
  simp only [he] at hm
  exact maximiserMeasurable.1.comp
    ((measurable_const.prodMk hm).prodMk measurable_fst.snd.snd)

public theorem measurable_stationary_covariance (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsRegularWhiteNoise l ξ P)
    (μ : Measure Height) [IsProbabilityMeasure μ] (b : ℝ) :
    Measurable (fun p : ℝ × Plane × Plane =>
      stationaryMeanCovariance η d v μ P ξ p.1 b p.2.1 p.2.2) := by
  let A := (ℝ × Plane × Plane) × Height
  let j (p : A × Ω) (z : Plane) := ((p.1.1.1, p.1.2, z), p.2)
  have hj {z : A × Ω → Plane} (hz : Measurable z) :
      Measurable (fun p => j p (z p)) :=
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk hz)).prodMk measurable_snd
  have h := measurable_smoothed_flow (η := η) hd hv hdl hξ b
  exact ((KPZ.measurable_covariance
    (P := P) (h.comp (hj measurable_fst.fst.snd.fst))
    (h.comp (hj measurable_fst.fst.snd.snd))).stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable

private theorem abs_mul_le_sq_average (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

private theorem bounded_pairing (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (m : Measure Plane) [IsProbabilityMeasure m] :
    0 ≤ pairing η d v l m m ∧ pairing η d v l m m ≤ v * rescale d η.autocorr 0 := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let K := torusPotential η d v l
  let B := v * rescale d η.autocorr 0
  have hb (x : Plane) : 0 ≤ K x ∧ K x ≤ B :=
    moments_periodized_pairPotential_bounds η hd hv hl hdl x
  have hm : Continuous K := moments_continuous_periodized_pairPotential η hd hl
  have h₀ (x : Plane) : 0 ≤ ∫ y, K (x - y) ∂m :=
    integral_nonneg fun y => (hb (x - y)).1
  have h₁ (x : Plane) : (∫ y, K (x - y) ∂m) ≤ B := by
    have hi : Integrable (fun y => K (x - y)) m :=
      Integrable.of_bound (hm.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hb (x - y)).1]; exact (hb _).2)
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const B) (fun y => (hb (x - y)).2)
  have hme : Measurable (fun x => ∫ y, K (x - y) ∂m) :=
    ((hm.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := m)).measurable
  have hi : Integrable (fun x => ∫ y, K (x - y) ∂m) m :=
    Integrable.of_bound hme.aestronglyMeasurable B
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h₀ x)]; exact h₁ x)
  change 0 ≤ (∫ x, ∫ y, K (x - y) ∂m ∂m) ∧ (∫ x, ∫ y, K (x - y) ∂m ∂m) ≤ B
  exact ⟨integral_nonneg h₀, by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hi (integrable_const B) h₁⟩

private theorem shifted_height_square_bound (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (U : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 U, ∀ b : ℝ, 0 < b → ∀ (h : Height),
    IsPeriodic l h → ∀ x : Plane,
      let Y := fun ω => valueAlong η d v ξ (t + b) t h x ω
      MemLp Y 2 P ∧ (∫ ω, Y ω ^ 2 ∂P) ≤ B := by
  obtain ⟨C, hC⟩ := valueMoment 1 le_rfl
  let K := v * rescale d η.autocorr 0
  have hK : 0 ≤ K := (bounded_pairing (η := η) hd hv hdl (Measure.dirac 0)).1.trans
    (bounded_pairing (η := η) hd hv hdl (Measure.dirac 0)).2
  refine ⟨max C 0 * (K * max U 0 + (K * max U 0) ^ 2), by positivity, ?_⟩
  intro t ht b hb h hh x
  dsimp only
  let ν := Measure.dirac h
  have hν : ∀ᵐ f : Height ∂ν, IsPeriodic l f :=
    (ae_dirac_iff (Tools.measurableSet_isPeriodic l)).2 hh
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have htb : t < t + b := by linarith
  have hmoment := hC η d v l hd hv hdl hlt Ω P ξ hξ ν (by infer_instance) hν x (t + b) t K ht.1 htb hK
  have hpair : ∀ r ∈ Icc 0 t, (∫⁻ f, ∫⁻ ω,
      ENNReal.ofReal (pairing η d v l
        (maximiser (t + b - r) (flow η d v ξ 0 r f ω) x)
        (maximiser (t + b - r) (flow η d v ξ 0 r f ω) x) ^ (2 * 1)) ∂P ∂ν)
      ≤ ENNReal.ofReal (K ^ (2 * 1)) := by
    intro r hr
    simp only [Nat.mul_one, ν, lintegral_dirac]
    have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr.1).2.2.1
    have he : ∀ᵐ ω ∂P, ENNReal.ofReal (pairing η d v l
        (maximiser (t + b - r) (flow η d v ξ 0 r h ω) x)
        (maximiser (t + b - r) (flow η d v ξ 0 r h ω) x) ^ 2) ≤ ENNReal.ofReal (K ^ 2) := by
      filter_upwards [hper] with ω hω
      let m := maximiser (t + b - r) (flow η d v ξ 0 r h ω) x
      let : IsProbabilityMeasure m :=
        Value.periodicMaximiser_probability (by linarith [hr.2]) hl hlt (hω _ hh).1 x
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (bounded_pairing hd hv hdl m).1
        (bounded_pairing hd hv hdl m).2 2)
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae he
  have hY := hmoment hpair t ⟨ht.1, le_rfl⟩
  simp only [ν, lintegral_dirac, Nat.mul_one, pow_one] at hY
  let Y := fun ω => valueAlong η d v ξ (t + b) t h x ω
  have hYm : Measurable Y := by
    have hm := (measurable_smoothed_flow (η := η) hd hv hdl hξ (t + b - t)).comp
      ((measurable_const (a := (t, h, x))).prodMk measurable_id)
    exact hm.sub_const _
  have hYi : Integrable (fun ω => Y ω ^ 2) P := by
    refine ⟨(hYm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg (Y ω))]
    exact lt_of_le_of_lt hY ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 hYi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hYi (ae_of_all _ fun ω => sq_nonneg (Y ω))
  rw [← he] at hY
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  refine hY.trans (ENNReal.ofReal_le_ofReal ?_)
  have htU : K * t ≤ K * max U 0 :=
    mul_le_mul_of_nonneg_left (ht.2.trans (le_max_left _ _)) hK
  have htK := mul_nonneg hK ht.1
  gcongr
  exact le_max_left _ _

public theorem fixed_flow_law {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : NoiseSpace l → Ω' → ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l ξ' P')
    {t : ℝ} (ht : 0 ≤ t) {h : Height} (hh : IsPeriodic l h) :
    P.map (flow η d v ξ 0 t h) = P'.map (flow η d v ξ' 0 t h) := by
  have hi {A : Type} [MeasurableSpace A] (Q : Measure A) [IsProbabilityMeasure Q] (M : MeasurableSpace A) :
      Indep (MeasurableSpace.comap (fun _ : A => h) inferInstance) M Q := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  have he := flowLaw η d v l hd hv hdl hlt _ P ξ hξ _ P' ξ' hξ' 0 0
    (fun _ => h) (fun _ => h) measurable_const measurable_const (by simp [Measure.map_const])
    (ae_of_all _ fun _ => hh) (hi _ _) (hi _ _) 1 (fun _ => t) (fun _ => ht)
  let f : Height × (Fin 1 → Height) → Height := fun p => p.2 0
  have hf : Measurable f := (measurable_pi_apply 0).comp measurable_snd
  have hm := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht
    (measurable_const (a := h))
  have hm' := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ' ht
    (measurable_const (a := h))
  simp only [zero_add] at he
  have he' := congrArg (Measure.map f) he
  rw [Measure.map_map hf (measurable_const.prodMk (Measurable.of_eval fun _ => hm)),
    Measure.map_map hf (measurable_const.prodMk (Measurable.of_eval fun _ => hm'))] at he'
  exact he'

public theorem measurable_smooth_readout (b : ℝ) :
    Measurable (fun p : Height × Plane => smoothedHeight b p.1 p.2) :=
  maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private theorem abs_covariance_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    {B : ℝ} (hBf : (∫ ω, f ω ^ 2 ∂P) ≤ B) (hBg : (∫ ω, g ω ^ 2 ∂P) ≤ B) :
    |cov[f, g; P]| ≤ B := by
  let f₀ := fun ω => f ω - ∫ u, f u ∂P
  let g₀ := fun ω => g ω - ∫ u, g u ∂P
  have hf₀ : MemLp f₀ 2 P := hf.sub (memLp_const _)
  have hg₀ : MemLp g₀ 2 P := hg.sub (memLp_const _)
  have hfs : Integrable (fun ω => f₀ ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hf₀.aestronglyMeasurable).1 hf₀
  have hgs : Integrable (fun ω => g₀ ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hg₀.aestronglyMeasurable).1 hg₀
  have hfn : (∫ ω, f₀ ω ^ 2 ∂P) ≤ B := by
    rw [← variance_eq_integral hf.aemeasurable]
    exact (variance_le_expectation_sq hf.aestronglyMeasurable).trans hBf
  have hgn : (∫ ω, g₀ ω ^ 2 ∂P) ≤ B := by
    rw [← variance_eq_integral hg.aemeasurable]
    exact (variance_le_expectation_sq hg.aestronglyMeasurable).trans hBg
  calc
    |cov[f, g; P]| ≤ ∫ ω, |f₀ ω * g₀ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (f₀ ω ^ 2 + g₀ ω ^ 2) / 2 ∂P :=
      integral_mono (hf₀.integrable_mul hg₀).abs ((hfs.add hgs).div_const 2)
        (fun _ => abs_mul_le_sq_average _ _)
    _ ≤ B := by
      rw [integral_div, integral_add hfs hgs]
      linarith only [hfn, hgn]

private theorem raw_covariance_bound (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (U : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 U, ∀ b : ℝ, 0 < b → ∀ (h : Height),
    IsPeriodic l h → ∀ x y : Plane,
      |cov[fun ω => smoothedHeight b (flow η d v ξ 0 t h ω) x,
           fun ω => smoothedHeight b (flow η d v ξ 0 t h ω) y; P]| ≤ B := by
  obtain ⟨B, hB, hY⟩ := shifted_height_square_bound (η := η) hd hv hdl hlt hξ U
  refine ⟨B, hB, ?_⟩
  intro t ht b hb h hh x y
  let F (z : Plane) (ω : Ω) := smoothedHeight b (flow η d v ξ 0 t h ω) z
  let A (z : Plane) := smoothedHeight (t + b) h z
  have hShift (z : Plane) : MemLp (fun ω => F z ω - A z) 2 P ∧
      (∫ ω, (F z ω - A z) ^ 2 ∂P) ≤ B := by
    simpa only [valueAlong, add_sub_cancel_left, F, A] using hY t ht b hb h hh z
  have hF (z : Plane) : MemLp (F z) 2 P := by
    convert (hShift z).1.add (memLp_const (A z)) using 1
    ext ω
    exact (sub_add_cancel _ _).symm
  change |cov[F x, F y; P]| ≤ B
  rw [← covariance_sub_const_left ((hF x).integrable (by norm_num)) (A x),
    ← covariance_sub_const_right ((hF y).integrable (by norm_num)) (A y)]
  exact abs_covariance_le (hShift x).1 (hShift y).1 (hShift x).2 (hShift y).2

public theorem stationary_covariance_bound (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (U : ℝ) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 U, ∀ b : ℝ, 0 < b → ∀ x y : Plane,
      |stationaryMeanCovariance η d v μ P ξ t b x y| ≤ B := by
  obtain ⟨B, hB, hCov⟩ := raw_covariance_bound (η := η) hd hv hdl hlt hξ U
  let : IsProbabilityMeasure μ := hμ.1
  refine ⟨B, hB, ?_⟩
  intro t ht b hb x y
  let F (z : Plane) (p : Height × Ω) := smoothedHeight b (flow η d v ξ 0 t p.1 p.2) z
  have hmF := StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht.1
  have hF (z : Plane) : Measurable (F z) := by
    exact (KPZ.measurable_smooth_at b z).comp hmF
  let C := fun h => cov[fun ω => F x (h, ω), fun ω => F y (h, ω); P]
  have hm : Measurable C := KPZ.measurable_covariance (hF x) (hF y)
  have hae : ∀ᵐ h ∂μ, |C h| ≤ B := hμ.2.1.mono fun h hh => hCov t ht b hb h hh.1 x y
  have hi : Integrable C μ := Integrable.of_bound hm.aestronglyMeasurable B
    (hae.mono fun _ hh => by rwa [Real.norm_eq_abs])
  change |∫ h, C h ∂μ| ≤ B
  have hle : (∫ h, |C h| ∂μ) ≤ ∫ _ : Height, B ∂μ :=
    integral_mono_ae hi.abs (integrable_const B) hae
  rw [integral_const, probReal_univ, one_smul] at hle
  exact (abs_integral_le_integral_abs (f := C)).trans hle

private theorem average_variance {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {F : X × Ω → ℝ} (hF : Measurable F) {B : ℝ}
    (h₂ : ∀ x, MemLp (fun ω => F (x, ω)) 2 P ∧ (∫ ω, F (x, ω) ^ 2 ∂P) ≤ B) :
    MemLp (fun ω => ∫ x, F (x, ω) ∂ν) 2 P ∧
      Var[fun ω => ∫ x, F (x, ω) ∂ν; P] =
        ∫ z : X × X, cov[fun ω => F (z.1, ω), fun ω => F (z.2, ω); P] ∂ν.prod ν := by
  let G (x : X) := ∫ ω, F (x, ω) ∂P
  have hG : Measurable G := (hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  let D (p : X × Ω) := F p - G p.1
  have hD : Measurable D := hF.sub (hG.comp measurable_fst)
  have hD₂ (x : X) : MemLp (fun ω => D (x, ω)) 2 P :=
    (h₂ x).1.sub (memLp_const (G x))
  have hDb (x : X) : (∫ ω, D (x, ω) ^ 2 ∂P) ≤ B := by
    change (∫ ω, (F (x, ω) - G x) ^ 2 ∂P) ≤ B
    rw [← variance_eq_integral (h₂ x).1.aemeasurable]
    exact (variance_le_expectation_sq (h₂ x).1.aestronglyMeasurable).trans (h₂ x).2
  have hFs : Integrable (fun p => F p ^ 2) (ν.prod P) := by
    refine (integrable_prod_iff (hF.pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun x => (memLp_two_iff_integrable_sq (h₂ x).1.aestronglyMeasurable).1 (h₂ x).1
    · simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine Integrable.of_bound ((hF.pow_const 2).stronglyMeasurable.integral_prod_right'
        (ν := P)).aestronglyMeasurable B (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact (h₂ x).2
  have hFi := ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hFs).integrable
    (by norm_num)
  let J (p : (X × X) × Ω) := D (p.1.1, p.2) * D (p.1.2, p.2)
  have hJ : Measurable J :=
    (hD.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hD.comp (measurable_fst.snd.prodMk measurable_snd))
  have hJi : Integrable J ((ν.prod ν).prod P) := by
    refine (integrable_prod_iff hJ.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun z => (hD₂ z.1).integrable_mul (hD₂ z.2)
    · refine Integrable.of_bound (hJ.norm.stronglyMeasurable.integral_prod_right'
          (ν := P)).aestronglyMeasurable B (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hs (x : X) := (memLp_two_iff_integrable_sq (hD₂ x).aestronglyMeasurable).1 (hD₂ x)
      calc
        _ ≤ ∫ ω, (D (z.1, ω) ^ 2 + D (z.2, ω) ^ 2) / 2 ∂P := by
          exact integral_mono ((hD₂ z.1).integrable_mul (hD₂ z.2)).norm
            (((hs z.1).add (hs z.2)).div_const 2) (fun ω => abs_mul_le_sq_average _ _)
        _ ≤ B := by
          rw [integral_div, integral_add (hs z.1) (hs z.2)]
          linarith only [hDb z.1, hDb z.2]
  let M := fun ω => ∫ x, F (x, ω) ∂ν
  have hM : Measurable M := (hF.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hmean : (∫ ω, M ω ∂P) = ∫ x, G x ∂ν := (integral_integral_swap (f := fun x ω => F (x, ω)) hFi).symm
  have hJmean : ∀ᵐ ω ∂P, (∫ z, J (z, ω) ∂ν.prod ν) =
      (M ω - ∫ u, M u ∂P) ^ 2 := by
    filter_upwards [hFi.prod_left_ae] with ω hω
    change (∫ z : X × X, D (z.1, ω) * D (z.2, ω) ∂ν.prod ν) = _
    rw [integral_prod_mul (fun x => D (x, ω)) (fun x => D (x, ω)), hmean]
    have he : (∫ x, D (x, ω) ∂ν) = M ω - ∫ x, G x ∂ν :=
      integral_sub hω hFi.integral_prod_left
    rw [he, pow_two]
  have hi := hJi.integral_prod_right.congr hJmean
  have hMp : MemLp M 2 P := by
    have hc : MemLp (fun ω => M ω - ∫ u, M u ∂P) 2 P :=
      (memLp_two_iff_integrable_sq (hM.sub_const _).aestronglyMeasurable).2 hi
    convert hc.add (memLp_const (∫ u, M u ∂P)) using 1
    ext ω
    exact (sub_add_cancel _ _).symm
  refine ⟨hMp, ?_⟩
  change Var[M; P] = ∫ z, ∫ ω, J (z, ω) ∂P ∂ν.prod ν
  rw [variance_eq_integral hM.aemeasurable, ← integral_prod J hJi,
    integral_prod_symm _ hJi, integral_congr_ae hJmean]

private theorem smoothed_translate (b : ℝ) (h : Height) (x y : Plane) :
    smoothedHeight b (h.comp ⟨fun z => x + z, by fun_prop⟩) y =
      smoothedHeight b h (x + y) := by
  unfold smoothedHeight
  congr 1
  let f := fun z : Plane => heatKernel b (x + y - z) * Real.exp (h z)
  have h (z : Plane) : x + y - (x + z) = y - z := by abel
  simpa only [f, h, ContinuousMap.comp_apply, ContinuousMap.coe_mk] using
    integral_add_left_eq_self f x

private theorem stationary_covariance_translate (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t)
    (b : ℝ) (x y : Plane) :
    stationaryMeanCovariance η d v μ P ξ t b x y =
      stationaryMeanCovariance η d v μ P ξ t b 0 (y - x) := by
  let e := AffineIsometryEquiv.constVAdd ℝ Plane x
  have ee (z : Plane) : e z = x + z := rfl
  have he (z w : Plane) : z - w ∈ lattice l ↔ e z - e w ∈ lattice l := by
    rw [ee, ee, add_sub_add_left_eq_sub]
  let A (h : Height) := h.comp ⟨e, e.continuous⟩
  have hA : Measurable A := (ContinuousMap.continuous_precomp _).measurable
  have hmap := (stationaryInvariance η d v l hd hv hdl hlt μ hμ).2 e he
  let S : ℝ × Plane → ℝ × Plane := fun p => (p.1, torusRep l (e p.2))
  obtain ⟨hS, hSmap, _⟩ := torusIsometry η d v l hd hv hdl hlt e he
  have hSmap' : (spaceTimeMeasure l).map S =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure l := by
    rw [show (spaceTimeMeasure l).map S = _ from hSmap]
    simp
  let ξe : NoiseSpace l → Ω → ℝ := mapNoise S 1 ξ
  have hξe : IsRegularWhiteNoise l ξe P :=
    (mapNoise_isWhiteNoise l l S 1 hS one_ne_zero hSmap' Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have htr := (flowTransform η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.1 e he
  let F (z : Plane) (h : Height) := smoothedHeight b h z
  have hF (z : Plane) : Measurable (F z) := KPZ.measurable_smooth_at b z
  let C (h : Height) :=
    cov[fun ω => F 0 (flow η d v ξ 0 t h ω),
      fun ω => F (y - x) (flow η d v ξ 0 t h ω); P]
  have hC : Measurable C := by
    have hm := StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht
    exact KPZ.measurable_covariance ((hF 0).comp hm) ((hF (y - x)).comp hm)
  calc
    _ = ∫ h, C (A h) ∂μ := by
      unfold stationaryMeanCovariance
      apply integral_congr_ae
      filter_upwards [hμ.2.1] with h hh
      have hm := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht
        (measurable_const (a := h))
      have hme := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξe ht
        (measurable_const (a := h))
      have hnoise := fixed_flow_law (η := η) hd hv hdl hlt hξ hξe ht hh.1
      rw [← covariance_map_fun (hF x).aestronglyMeasurable (hF y).aestronglyMeasurable hm.aemeasurable,
        hnoise, covariance_map_fun (hF x).aestronglyMeasurable (hF y).aestronglyMeasurable hme.aemeasurable]
      have hObs (z : Plane) :
          (fun ω => F (x + z) (flow η d v ξe 0 t h ω)) =ᵐ[P]
            fun ω => F z (flow η d v ξ 0 t (A h) ω) := by
        filter_upwards [htr] with ω hω
        have hflo := hω h hh.1
        change A (flow η d v ξe 0 t h ω) = flow η d v ξ 0 t (A h) ω at hflo
        have heq : F z (A (flow η d v ξe 0 t h ω)) = F (x + z) (flow η d v ξe 0 t h ω) :=
          smoothed_translate b _ x z
        rw [← heq, hflo]
      apply KPZ.covariance_congr_ae
      · simpa only [add_zero] using hObs 0
      · simpa only [add_sub_cancel] using hObs (y - x)
    _ = ∫ h, C h ∂μ := by rw [← integral_map hA.aemeasurable hC.aestronglyMeasurable, hmap]
    _ = _ := rfl

private theorem smoothed_periodic (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) {s : ℝ} (hs : 0 < s) :
    IsPeriodic l (smoothedHeight s h) :=
  (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh) s
    hs).2.2.1 l hh

private theorem smooth_integrable_cell (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hh : IsPeriodic l h) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (smoothedHeight s h) (cell l) := by
  have hc := (smoothedHeightCalculus h (KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h)
    hh) s hs).2.1.continuous
  exact (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 l.toReal)).mono_set
    (KPZ.cell_subset_ball hl hlt)

private theorem cell_variance_at_height (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) {h : Height} (hh : IsPeriodic l h)
    {ν : Measure Plane} [IsProbabilityMeasure ν]
    (hν : ∀ g : Plane → ℝ, (∫ x, g x ∂ν) = (l.toReal ^ 2)⁻¹ * ∫ x in cell l, g x) :
    let Φ := fun k : Height => cellMean l (smoothedHeight b k)
    let F (z : Plane) (ω : Ω) := smoothedHeight b (flow η d v ξ 0 t h ω) z
    MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
    condVariance η d v P ξ t Φ h = ∫ z : Plane × Plane, cov[F z.1, F z.2; P] ∂ν.prod ν := by
  let Φ := fun k : Height => cellMean l (smoothedHeight b k)
  let F (p : Plane × Ω) := smoothedHeight b (flow η d v ξ 0 t h p.2) p.1
  let V := (volume : Measure Plane).restrict (cell l)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hflow := StationaryProof.measurable_random_flow (η := η) hd hv hdl hξ ht
    (measurable_const (a := h))
  have hj : Measurable (fun p : Plane × Ω => ((b, flow η d v ξ 0 t h p.2), p.1)) :=
    (measurable_const.prodMk (hflow.comp measurable_snd)).prodMk measurable_fst
  have hF : Measurable F := maximiserMeasurable.1.comp hj
  let a := l.toReal ^ 2
  obtain ⟨D, _, hD⟩ := shifted_height_square_bound (η := η) hd hv hdl hlt hξ t
  have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  let A := smoothedHeight (t + b) h
  let G (q : Plane × Ω) := F q - A q.1
  have hAm : Measurable (fun x : Plane => A x) := by
    have hj' : Measurable (fun x : Plane => ((t + b, h), x)) :=
      measurable_const.prodMk measurable_id
    exact maximiserMeasurable.1.comp hj'
  have hG : Measurable G := hF.sub (hAm.comp measurable_fst)
  have hg (x : Plane) := hD t ⟨ht, le_rfl⟩ b hb h hh x
  have h₂ (x : Plane) : MemLp (fun ω => G (x, ω)) 2 P ∧
      (∫ ω, G (x, ω) ^ 2 ∂P) ≤ D := by
    simpa only [G, F, A, valueAlong, add_sub_cancel_left] using hg x
  obtain ⟨hi, he⟩ := average_variance (ν := ν) hG h₂
  have hAi : Integrable A V := smooth_integrable_cell hl hlt hh (by linarith)
  have hEq : (fun ω => (∫ x, G (x, ω) ∂ν) + ∫ x, A x ∂ν) =ᵐ[P]
      fun ω => Φ (flow η d v ξ 0 t h ω) := by
    filter_upwards [hper] with ω hω
    have hFi : Integrable (fun x => F (x, ω)) V :=
      smooth_integrable_cell hl hlt (hω h hh).1 hb
    simp only [hν, G]
    rw [integral_sub hFi hAi]
    change a⁻¹ * (_ - _) + a⁻¹ * _ = a⁻¹ * _
    ring
  have hvEq : condVariance η d v P ξ t Φ h = Var[fun ω => ∫ x, G (x, ω) ∂ν; P] := by
    unfold condVariance
    rw [← variance_congr hEq, variance_add_const hi.aestronglyMeasurable]
  have hCovEq (z : Plane × Plane) :
      cov[fun ω => G (z.1, ω), fun ω => G (z.2, ω); P] = cov[fun ω => F (z.1, ω), fun ω => F (z.2, ω); P] := by
    have hInt (x : Plane) : Integrable (fun ω => F (x, ω)) P := by
      convert ((h₂ x).1.add (memLp_const (A x))).integrable (by norm_num) using 1
      ext ω
      exact (sub_add_cancel _ _).symm
    change cov[fun ω => F (z.1, ω) - A z.1, fun ω => F (z.2, ω) - A z.2; P] = _
    rw [covariance_sub_const_left (hInt z.1), covariance_sub_const_right (hInt z.2)]
  refine ⟨(memLp_congr_ae hEq).1 (hi.add (memLp_const _)), ?_⟩
  rw [hvEq, he]
  exact integral_congr_ae (ae_of_all _ hCovEq)

end MeasurementReduction

open MeasurementReduction in
public theorem stationaryMeanCellVariance : StationaryMeanCellVariance.Stmt := by
  intro η l hlt Ω _ P _ ξ hξ d v hd hv hdl μ hμ t b ht hb
  dsimp only
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  let a := l.toReal ^ 2
  have ha : 0 < a := sq_pos_of_pos hL
  let V := (volume : Measure Plane).restrict (cell l)
  have hvV : V univ = ENNReal.ofReal a := by
    change volume.restrict (cell l) univ = ENNReal.ofReal (l.toReal ^ 2)
    rw [Measure.restrict_apply_univ, show l = ENNReal.ofReal l.toReal from
      (ENNReal.ofReal_toReal hlt.ne).symm, Tools.volume_cell hL]
    rw [ENNReal.toReal_ofReal hL.le, ENNReal.ofReal_pow hL.le]
  let : IsFiniteMeasure V := ⟨by rw [hvV]; exact ENNReal.ofReal_lt_top⟩
  let ν := (ENNReal.ofReal a)⁻¹ • V
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  let : IsProbabilityMeasure ν := ⟨by
    change ((ENNReal.ofReal a)⁻¹ • V) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, hvV, ENNReal.inv_mul_cancel ha₀ ENNReal.ofReal_ne_top]⟩
  have hν (g : Plane → ℝ) : (∫ x, g x ∂ν) = a⁻¹ * ∫ x, g x ∂V := by
    change (∫ x, g x ∂((ENNReal.ofReal a)⁻¹ • V)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  let F (p : (Height × Plane) × Ω) := smoothedHeight b (flow η d v ξ 0 t p.1.1 p.2) p.1.2
  have hm := StationaryProof.measurable_flow (η := η) hd hv hdl hξ ht
  have hj : Measurable (fun p : (Height × Plane) × Ω =>
      ((b, flow η d v ξ 0 t p.1.1 p.2), p.1.2)) :=
    (measurable_const.prodMk (hm.comp (measurable_fst.fst.prodMk measurable_snd))).prodMk
      measurable_fst.snd
  have hF : Measurable F := maximiserMeasurable.1.comp hj
  let C (p : (Plane × Plane) × Height) := cov[fun ω => F ((p.2, p.1.1), ω),
    fun ω => F ((p.2, p.1.2), ω); P]
  have hC : Measurable C := by
    exact KPZ.measurable_covariance (P := P)
      (hF.comp ((measurable_fst.snd.prodMk measurable_fst.fst.fst).prodMk measurable_snd))
      (hF.comp ((measurable_fst.snd.prodMk measurable_fst.fst.snd).prodMk measurable_snd))
  obtain ⟨B, hB, hCov⟩ := raw_covariance_bound (η := η) hd hv hdl hlt hξ t
  have hCb (z : Plane × Plane) : ∀ᵐ h ∂μ, |C (z, h)| ≤ B :=
    hμ.2.1.mono fun h hh => hCov t ⟨ht, le_rfl⟩ b hb h hh.1 z.1 z.2
  have hCi : Integrable C ((ν.prod ν).prod μ) := by
    refine Integrable.of_bound hC.aestronglyMeasurable B ?_
    apply (Measure.ae_prod_iff_ae_ae (hC.norm (measurableSet_Iic (a := B)))).2
    exact ae_of_all _ fun z => (hCb z).mono fun h hh => by
      change ‖C (z, h)‖ ≤ B
      rwa [Real.norm_eq_abs]
  let Φ := fun h : Height => cellMean l (smoothedHeight b h)
  let CV := condVariance η d v P ξ t Φ
  have hAvg : ∀ᵐ h ∂μ, MemLp (fun ω => Φ (flow η d v ξ 0 t h ω)) 2 P ∧
      CV h = ∫ z, C (z, h) ∂ν.prod ν :=
    hμ.2.1.mono fun h hh => cell_variance_at_height hd hv hdl hlt hξ ht hb hh.1
      (ν := ν) hν
  have hper := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).2.2.1
  have hi : Integrable (fun h => ∫ z, C (z, h) ∂ν.prod ν) μ := hCi.integral_prod_right
  have hCV : Integrable CV μ := hi.congr (hAvg.mono fun _ h => h.2.symm)
  let K (z : Plane × Plane) := stationaryMeanCovariance η d v μ P ξ t b z.1 z.2
  have hKm : Measurable K := (hC.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  obtain ⟨M, _, hM⟩ := stationary_covariance_bound (η := η) hd hv hdl hlt hξ t hμ
  have hKb (z : Plane × Plane) : |K z| ≤ M := hM t ⟨ht, le_rfl⟩ b hb z.1 z.2
  let κ := fun y => K (0, y)
  have hκm : Measurable κ :=
    hKm.comp (show Measurable (fun y : Plane => ((0 : Plane), y)) from
      measurable_const.prodMk measurable_id)
  have hκ : Integrable κ V := Integrable.of_bound
    hκm.aestronglyMeasurable M
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hKb (0, y))
  have hκper : IsPeriodic l κ := by
    intro w hw y
    apply integral_congr_ae
    filter_upwards [hμ.2.1] with h hh
    apply KPZ.covariance_congr_ae (EventuallyEq.rfl)
    filter_upwards [hper] with ω hω
    exact smoothed_periodic hl hlt (hω h hh.1).1 hb w hw y
  have hKi : Integrable K (ν.prod ν) := Integrable.of_bound hKm.aestronglyMeasurable M
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hKb z)
  have htrans (x : Plane) : (∫ y, K (x, y) ∂ν) = a⁻¹ * ∫ y, κ y ∂V := by
    simp_rw [hν, show ∀ y, K (x, y) = κ (y - x) from fun y =>
      stationary_covariance_translate (η := η) hd hv hdl hlt hξ hμ ht b x y]
    dsimp only [V]
    congr 1
    simpa only [sub_eq_add_neg] using ValueProof.integral_cell_translate hl hlt hκper (-x)
  refine ⟨hκ, hCV, hAvg.mono fun _ h => h.1, ?_⟩
  calc
    _ = ∫ h, ∫ z, C (z, h) ∂ν.prod ν ∂μ :=
      integral_congr_ae (hAvg.mono fun _ h => h.2)
    _ = ∫ z, K z ∂ν.prod ν := (integral_integral_swap (f := fun z h => C (z, h)) hCi).symm
    _ = a⁻¹ * (∫ y, κ y ∂V) := by
      rw [integral_prod K hKi]
      simp_rw [htrans, integral_const, probReal_univ, one_smul]
    _ = _ := rfl

end KPZ.Foundations

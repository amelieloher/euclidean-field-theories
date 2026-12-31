module

public import KPZ.Statements.Sec06.Covariance
public import KPZ.Statements.Sec05.Value
import KPZ.Proofs.Sec06.FirstOrder.Bracket
import KPZ.Proofs.Sec06.FirstOrder.Heat
import KPZ.Proofs.Sec06.FirstOrder.Stationary
import KPZ.Proofs.Closed.FoundationsValueDriftCentres
import KPZ.Proofs.Closed.FoundationsValueMoment
import KPZ.Proofs.Closed.FoundationsStationaryKernel
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsStationarySmallStrength
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.Value.MomentEstimates
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import KPZ.Proofs.Common.Moments
import KPZ.Proofs.Common.Lattice

/-!
# First-order conditional covariance

The value drift identity gives the cross bracket at first order
(the proof of Lemma 6.9). The stationary pointwise moment bound controls
the density replacement in the proof of Lemma 6.9. The change of time
variable and the fixed-cutoff weak coordinate give the stated limit.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.FirstOrder

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem mean_drift_error (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t) (x y : Plane) {B : ℝ}
    (hval : ∀ h : Height, IsPeriodic l h → ∀ r ∈ Icc 0 t, ∀ z : Plane,
      let Y := fun ω => valueAlong η d v ξ (1 + t) r h z ω
      MemLp Y 2 P ∧ (∫ ω, |Y ω| ∂P) ≤ B) :
    let K := v * rescale d η.autocorr 0
    |stationaryMeanCovariance η d v μ P ξ t 1 x y -
      (∫ r in (0 : ℝ)..t, ∫ h, ∫ ω, flowCrossBracket η d v ξ (1 + t) x y r h ω ∂P ∂μ)| ≤
        t * (K * B) + (t * (K / 2)) ^ 2 := by
  dsimp only
  let : IsProbabilityMeasure μ := hμ.1
  let S := 1 + t
  have hS : t < S := by dsimp [S]; linarith
  have hSt : S - t = 1 := by dsimp only [S]; ring
  let J := volume.restrict (Ioc (0 : ℝ) t)
  let A (p : (ℝ × Height) × Ω) := flowCrossBracket η d v ξ S x y p.1.1 p.1.2 p.2
  let M (p : ℝ × Height) := ∫ ω, A (p, ω) ∂P
  let C (h : Height) := cov[fun ω => smoothedHeight 1 (flow η d v ξ 0 t h ω) x,
    fun ω => smoothedHeight 1 (flow η d v ξ 0 t h ω) y; P]
  let K := v * rescale d η.autocorr 0
  have hA : Measurable A := measurable_crossBracket hd hv hdl hξ.toIsWhiteNoise S x y
  have hM : Measurable M := (hA.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hb (r : ℝ) (hr : r ∈ Icc 0 t) (h : Height) (hh : IsPeriodic l h) : |M (r, h)| ≤ K := by
    have H := flowCrossBracket_bound (η := η) hd hv hdl hlt hξ hh hr.1 (hr.2.trans_lt hS) x y
    have hP : P Set.univ = 1 := measure_univ
    have H' := norm_integral_le_of_norm_le_const (f := fun ω => A ((r, h), ω))
      (show ∀ᵐ ω ∂P, ‖A ((r, h), ω)‖ ≤ K by simpa only [A, K, Real.norm_eq_abs] using H)
    simpa only [Real.norm_eq_abs, measureReal_def, hP, ENNReal.toReal_one, mul_one, M] using H'
  have hi : Integrable M (J.prod μ) := by
    refine Integrable.of_bound hM.aestronglyMeasurable K ?_
    have hme : MeasurableSet {p : ℝ × Height | ‖M p‖ ≤ K} :=
      measurableSet_le hM.norm measurable_const
    refine (Measure.ae_prod_iff_ae_ae hme).mpr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
    filter_upwards [hμ.2.1] with h hh
    simpa only [Real.norm_eq_abs] using hb r (Ioc_subset_Icc_self hr) h hh.1
  have hswap : (∫ h, (∫ r in (0 : ℝ)..t, M (r, h)) ∂μ) =
      ∫ r in (0 : ℝ)..t, ∫ h, M (r, h) ∂μ := by
    simp only [intervalIntegral.integral_of_le ht]
    exact (integral_integral_swap (f := fun r h => M (r, h)) hi).symm
  have hF (z : Plane) : Measurable (fun p : Height × Ω => smoothedHeight 1 (flow η d v ξ 0 t p.1 p.2) z) := by
    let i : Height × Ω → (ℝ × Height) × Ω := fun p => ((t, p.1), p.2)
    have hi' : Measurable i := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hf : Measurable (fun p : Height × Ω => flow η d v ξ 0 t p.1 p.2) := by
      simpa only [Function.comp_def, i, max_eq_right ht] using
        (Foundations.measurable_valueFlow (η := η) hd hv hdl hξ.toIsWhiteNoise).comp hi'
    exact Foundations.maximiserMeasurable.1.comp
      ((measurable_const.prodMk hf).prodMk measurable_const)
  have hC : Measurable C := KPZ.measurable_covariance (hF x) (hF y)
  let R (h : Height) := C h - ∫ r in (0 : ℝ)..t, M (r, h)
  have hR : Measurable R := by
    have hI : Measurable (fun h => ∫ r, M (r, h) ∂J) :=
      ((hM.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := J)).measurable
    simp only [R, intervalIntegral.integral_of_le ht]
    exact hC.sub hI
  have hRb : ∀ᵐ h ∂μ, |R h| ≤ t * (K * B) + (t * (K / 2)) ^ 2 := by
    filter_upwards [hμ.2.1] with h hh
    have H := covariance_drift_error (η := η) Foundations.valueDriftCentres hd hv hdl hlt
      hξ hh.1 ht hS x y (hval h hh.1)
    simpa only [R, C, M, A, hSt, K] using H
  have hRi : Integrable R μ := Integrable.of_bound hR.aestronglyMeasurable _
    (by simpa only [Real.norm_eq_abs] using hRb)
  have hMi : Integrable (fun h => ∫ r in (0 : ℝ)..t, M (r, h)) μ := by
    simpa only [intervalIntegral.integral_of_le ht, Function.comp_def, Prod.swap] using hi.swap.integral_prod_left
  have hCi : Integrable C μ := by
    refine (hRi.add hMi).congr (ae_of_all _ fun h => ?_)
    exact sub_add_cancel _ _
  change |(∫ h, C h ∂μ) - (∫ r in (0 : ℝ)..t, ∫ h, M (r, h) ∂μ)| ≤ _
  rw [← hswap, ← integral_sub hCi hMi]
  have hU : μ Set.univ = 1 := measure_univ
  have H := norm_integral_le_of_norm_le_const (f := R)
    (show ∀ᵐ h ∂μ, ‖R h‖ ≤ t * (K * B) + (t * (K / 2)) ^ 2 by
      simpa only [Real.norm_eq_abs] using hRb)
  simpa only [R, K, Real.norm_eq_abs, measureReal_def, hU, ENNReal.toReal_one, mul_one] using H

private noncomputable def linearRate (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (y : Plane) (r : ℝ) : ℝ :=
  ∫ z, rescale d η.autocorr z * periodize l (heatKernel (2 * (1 + r))) (y - z)

private theorem measurable_linearRate (η : Mollifier) (d : ℝ) (l : ℝ≥0∞) (y : Plane) :
    Measurable (linearRate η d l y) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  have hm : Measurable (fun p : ℝ × Plane => periodize l
      (heatKernel (2 * (1 + p.1))) (y - p.2)) := by
    unfold periodize
    refine Measurable.tsum fun β => ?_
    let F (p : ℝ × Plane) := (2 * (1 + p.1), y - p.2 - (β : Plane))
    have hF : Measurable F := ((measurable_const.add measurable_fst).const_mul 2).prodMk
      ((measurable_const.sub measurable_snd).sub_const (β : Plane))
    exact resolvent_measurable_heatKernel.comp hF
  exact (((resolvent_continuous_rescale_autocorr η d).measurable.comp measurable_snd).mul
    hm).stronglyMeasurable.integral_prod_right'.measurable

private theorem free_bracket_rate (η : Mollifier) {l : ℝ≥0∞} (hlt : l < ⊤)
    {d : ℝ} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (y : Plane) {r : ℝ} (hr : 0 ≤ r) :
    pairing η d 1 l (freeEndpoint (1 + r) 0) (freeEndpoint (1 + r) y) = linearRate η d l y r := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hs : 0 < 1 + r := by linarith
  rw [Energy.pairing_eq_strength_mul, one_mul, freeEndpoint_integral hs]
  simp_rw [freeEndpoint_integral hs, mul_comm (heatKernel (1 + r) (y - _)) _]
  have H := free_crossBracket η hl hlt hd hdl hs y
  dsimp only at H
  simpa only [linearRate, mul_comm (heatKernel (1 + r) (y - _)) _] using H

private theorem mean_bracket_error (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height}
    (hμ : IsStationaryLaw η d v l μ) {t : ℝ} (ht : 0 ≤ t) (y : Plane)
    {B : ℝ}
    (herror : ∀ s : ℝ, 0 < s →
      |(∫ h : Height, pairing η d 1 l (maximiser s h 0) (maximiser s h y) ∂μ) -
        pairing η d 1 l (freeEndpoint s 0) (freeEndpoint s y)| ≤ B) :
    |(∫ r in (0 : ℝ)..t, ∫ h, ∫ ω, flowCrossBracket η d v ξ (1 + t) 0 y r h ω ∂P ∂μ) -
      v * linearSmoothedCovariance η d l t y| ≤ t * (v * B) := by
  let : IsProbabilityMeasure μ := hμ.1
  let A (r : ℝ) := ∫ h, ∫ ω, flowCrossBracket η d v ξ (1 + t) 0 y r h ω ∂P ∂μ
  let L (r : ℝ) := linearRate η d l y (t - r)
  have hAm : Measurable A := ((measurable_crossBracket (η := η) hd hv hdl hξ.toIsWhiteNoise
    (1 + t) 0 y).stronglyMeasurable.integral_prod_right' (ν := P)).integral_prod_right' (ν := μ)
    |>.measurable
  have hLm : Measurable L := (measurable_linearRate η d l y).comp (measurable_const.sub measurable_id)
  have Lintegral : (∫ r in (0 : ℝ)..t, L r) = linearSmoothedCovariance η d l t y := by
    dsimp only [L]
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    rfl
  have hb (r : ℝ) (hr : r ∈ Icc 0 t) :
      |A r - v * L r| ≤ v * B := by
    have hrS : r < 1 + t := by linarith [hr.2]
    have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
    dsimp only [A]
    rw [crossBracket_stationary Foundations.stationaryKernel hd hv hdl hlt hξ hμ hr.1 hrS,
      ← mul_sub, abs_mul, abs_of_nonneg hv]
    have he := herror (1 + t - r) (sub_pos.mpr hrS)
    rw [show 1 + t - r = 1 + (t - r) by ring, free_bracket_rate η hlt hd hdl y htr] at he
    simpa only [L, show 1 + t - r = 1 + (t - r) by ring] using mul_le_mul_of_nonneg_left he hv
  have hZ (r : ℝ) (hr : r ∈ Icc 0 t) : |L r| ≤ rescale d η.autocorr 0 := by
    have htr := sub_nonneg.mpr hr.2
    have hs : 0 < 1 + (t - r) := by linarith
    let (z : Plane) : IsProbabilityMeasure (freeEndpoint (1 + (t - r)) z) := freeEndpoint_probability hs z
    dsimp only [L]
    rw [← free_bracket_rate η hlt hd hdl y htr]
    obtain ⟨h0, hn⟩ := pairing_bound η hd zero_le_one hdl
      (freeEndpoint (1 + (t - r)) 0) (freeEndpoint (1 + (t - r)) y)
    simpa only [abs_of_nonneg h0, one_mul] using hn
  have bound {f : ℝ → ℝ} {K : ℝ} (hm : Measurable f) (hK : ∀ r ∈ Icc 0 t, |f r| ≤ K) :
      IntervalIntegrable f volume 0 t ∧ |∫ r in (0 : ℝ)..t, f r| ≤ t * K := by
    have H := time_average_bound (P := P) (F := fun r _ => f r) ht (hm.comp measurable_fst)
      (by simpa using hK)
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] using H
  have hLi := (bound hLm hZ).1
  have hEi := bound (hAm.sub (hLm.const_mul v)) hb
  have hAi : IntervalIntegrable A volume 0 t := by
    convert hEi.1.add (hLi.const_mul v) using 1
    ext r
    simp only [Pi.sub_apply]
    ring
  change |(∫ r in (0 : ℝ)..t, A r) - v * linearSmoothedCovariance η d l t y| ≤ _
  rw [← Lintegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hAi (hLi.const_mul v)]
  exact hEi.2

end KPZ.FirstOrder

namespace KPZ

open FirstOrder

/-- At fixed cutoff and period, the covariance divided by the reference strength
converges to the smoothed linear covariance. -/
public theorem smoothedCovarianceFirstOrder_of : SmoothedCovarianceFirstOrder.Stmt := by
  intro η Ω _ P _ l ξ hξ hl hlt d hd hd1 t ht y μ hμ
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd1).trans hl
  obtain ⟨D, _, hD⟩ := value_increment_bound Foundations.valueMoment η hd hdl hlt
  obtain ⟨B, _, hB⟩ := stationary_pairing_error η hd hdl hlt
    Foundations.stationaryMoments Foundations.stationarySmallStrength
  obtain ⟨_, _, _, _, _, _, _, _, hcoord⟩ := Foundations.weakCouplingCoordinate η
  obtain ⟨δ, C, hδ, _, hrate⟩ := hcoord d ⟨hd, hd1⟩
  let W := rescale d η.autocorr 0
  let κ (v : ℝ) := stationaryMeanCovariance η d v (μ v) P ξ t 1 0 y
  let k := linearSmoothedCovariance η d l t y
  let u := referenceCoupling η d
  have hvzero : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsqrt : Tendsto (fun v : ℝ => Real.sqrt v) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hvzero
  have hκrate : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      |κ v / v - k| ≤ t * (W * D) * Real.sqrt v + (t * (W / 2)) ^ 2 * v +
        t * B * Real.sqrt v := by
    filter_upwards [hμ, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with v hstat hv
    let A := ∫ r in (0 : ℝ)..t, ∫ h, ∫ ω,
      flowCrossBracket η d v ξ (1 + t) 0 y r h ω ∂P ∂(μ v)
    have hT : t < 1 + t := by linarith
    have h₁ : |κ v - A| ≤ t * (v * W * (D * Real.sqrt v)) + (t * (v * W / 2)) ^ 2 :=
      mean_drift_error hd hv.1.le hdl hlt hξ hstat ht.1 0 y
        (fun _ hh => hD hv.1.le hv.2 hξ hh ht.1 ht.2 hT)
    have h₂ : |A - v * k| ≤ t * (v * (B * Real.sqrt v)) :=
      mean_bracket_error hd hv.1.le hdl hlt hξ hstat ht.1 y
        (fun s hs => hB hv.1 hv.2 hstat hs 0 y)
    have he := (abs_sub_le (κ v) A (v * k)).trans (add_le_add h₁ h₂)
    rw [show κ v / v - k = (κ v - v * k) / v by field_simp [hv.1.ne'], abs_div, abs_of_pos hv.1]
    apply (div_le_iff₀ hv.1).mpr
    exact he.trans_eq (by ring)
  have hκ : Tendsto (fun v => κ v / v) (𝓝[>] 0) (𝓝 k) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (g := fun v => t * (W * D) * Real.sqrt v + (t * (W / 2)) ^ 2 * v +
      t * B * Real.sqrt v) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · simpa only [Real.dist_eq] using hκrate
    · simpa only [mul_zero, add_zero] using
        ((hsqrt.const_mul (t * (W * D))).add (hvzero.const_mul ((t * (W / 2)) ^ 2))).add
          (hsqrt.const_mul (t * B))
  have hu : Tendsto (fun v => u v / v) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (g := fun v => C * v) (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT hδ] with v hv
      simpa only [Real.dist_eq] using (hrate v hv).2
    · simpa only [mul_zero] using hvzero.const_mul C
  have H := hκ.div hu one_ne_zero
  have he : (fun v => (κ v / v) / (u v / v)) =ᶠ[𝓝[>] 0] fun v => κ v / u v := by
    filter_upwards [Ioc_mem_nhdsGT hδ] with v hv
    rw [div_div_div_cancel_right₀ hv.1.ne']
  simpa only [div_one, κ, k, u] using H.congr' he

end KPZ

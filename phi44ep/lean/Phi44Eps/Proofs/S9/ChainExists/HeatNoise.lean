module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.S9.ChainExists.Process
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The noise of the observations as an integral over the heat kernels

Paper `paper/phi44eps.tex`, lines 171–179 and 2954–2959. The matrix `D_{r,R}` is `c ∫ p_t t^{-1-β} dt` over the times `r² < t ≤ R²`. By the semigroup property
`p_t(x - y) = ∑_z p_{t/2}(x - z) p_{t/2}(y - z)` its entries are the inner products of the functions `(t,z) ↦ 1(r² < t ≤ R²) (c t^{-1-β})^{1/2} p_{t/2}(x - z)` in `L²` of the
times and the sites, and for two lengths `r, r'` the inner product is the entry of `D_{max(r,r'),R}`. So the noise exists by `exists_noise`. The statement is for an abstract family
of kernels, and is used for `ℤ³` and for the tori.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Phi44Eps.Proofs.ChainExists

/-- The times `r² < t ≤ R²`. -/
@[expose] def windowTimes (r : ℝ) (R : ℝ≥0∞) : Set ℝ := {t | r ^ 2 < t ∧ (R ≠ ⊤ → t ≤ R.toReal ^ 2)}

theorem measurableSet_windowTimes (r : ℝ) (R : ℝ≥0∞) : MeasurableSet (windowTimes r R) := by
  by_cases h : R = ⊤
  · have e : windowTimes r R = Ioi (r ^ 2) := ext fun t => ⟨fun ht => ht.1, fun ht => ⟨ht, fun h' => absurd h h'⟩⟩
    exact e ▸ measurableSet_Ioi
  · have e : windowTimes r R = Ioc (r ^ 2) (R.toReal ^ 2) := ext fun t => ⟨fun ht => ⟨ht.1, ht.2 h⟩, fun ht => ⟨ht.1, fun _ => ht.2⟩⟩
    exact e ▸ measurableSet_Ioc

theorem windowTimes_subset (r : ℝ) (R : ℝ≥0∞) : windowTimes r R ⊆ Ioi (r ^ 2) := fun _ h => h.1

private theorem windowTimes_inter {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (R : ℝ≥0∞) {t : ℝ} :
    t ∈ windowTimes (max r r') R ↔ t ∈ windowTimes r R ∧ t ∈ windowTimes r' R := by
  have h : max r r' ^ 2 < t ↔ r ^ 2 < t ∧ r' ^ 2 < t := by
    rcases le_total r r' with h | h
    · have := pow_le_pow_left₀ hr.le h 2
      rw [max_eq_right h]
      exact ⟨fun h' => ⟨this.trans_lt h', h'⟩, fun h' => h'.2⟩
    · have := pow_le_pow_left₀ hr'.le h 2
      rw [max_eq_left h]
      exact ⟨fun h' => ⟨h', this.trans_lt h'⟩, fun h' => h'.1⟩
  simp only [windowTimes, mem_ofPred_eq, h]
  tauto

section Heat

variable {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ} {c β : ℝ}

omit [AddCommGroup X] in
theorem integrableOn_heatWeight (hβ : 0 < β) (hc : ∀ x, Continuous fun t => p t x) (h0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ p t x) (h1 : ∀ t, 0 ≤ t → ∀ x, p t x ≤ 1)
    {a : ℝ} (ha : 0 < a) (x : X) : IntegrableOn (fun t => p t x * t ^ (-1 - β)) (Ioi a) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) ha) ((hc x).measurable.mul (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - β) := Real.rpow_nonneg ht0.le _
  rw [Real.norm_of_nonneg (mul_nonneg (h0 t ht0.le x) hp)]
  exact mul_le_of_le_one_left hp (h1 t ht0.le x)

/-- The function `(t,z) ↦ 1(r² < t ≤ R²) (c t^{-1-β})^{1/2} p_{t/2}(x - z)`. -/
private noncomputable def heatVec (p : ℝ → X → ℝ) (c β : ℝ) (R : ℝ≥0∞) (r : ℝ) (x : X) (q : ℝ × X) : ℝ :=
  (windowTimes r R).indicator (fun t => √(c * t ^ (-1 - β)) * p (t / 2) (x - q.2)) q.1

variable [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

private theorem measurable_heatVec (hc : ∀ x, Continuous fun t => p t x) (R : ℝ≥0∞) (r : ℝ) (x : X) : Measurable (heatVec p c β R r x) := by
  refine measurable_from_prod_countable_left fun z => ?_
  refine Measurable.indicator ?_ (measurableSet_windowTimes r R)
  have h : Measurable fun t : ℝ => p (t / 2) (x - z) := ((hc (x - z)).comp (continuous_id.div_const 2)).measurable
  exact Measurable.mul (by fun_prop) h

omit [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem heatVec_nonneg (h0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ p t x) (R : ℝ≥0∞) (r : ℝ) (x : X) (q : ℝ × X) : 0 ≤ heatVec p c β R r x q := by
  refine indicator_nonneg (fun t ht => mul_nonneg (Real.sqrt_nonneg _) (h0 _ ?_ _)) _
  have := (sq_nonneg r).trans_lt ht.1
  positivity

private theorem lintegral_heatVec (hc0 : 0 ≤ c) (hc : ∀ x, Continuous fun t => p t x) (h0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ p t x)
    (hs : ∀ t, 0 < t → ∀ x y, HasSum (fun z => p (t / 2) (x - z) * p (t / 2) (y - z)) (p t (x - y))) (R : ℝ≥0∞) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (x y : X) :
    ∫⁻ q, ENNReal.ofReal (heatVec p c β R r x q * heatVec p c β R r' y q) ∂((volume : Measure ℝ).prod Measure.count) =
      ∫⁻ t in windowTimes (max r r') R, ENNReal.ofReal (c * (p t (x - y) * t ^ (-1 - β))) := by
  have hm : Measurable fun q => heatVec p c β R r x q * heatVec p c β R r' y q := (measurable_heatVec hc R r x).mul (measurable_heatVec hc R r' y)
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
    ← lintegral_indicator (measurableSet_windowTimes _ R)]
  refine lintegral_congr fun t => ?_
  rw [lintegral_count]
  by_cases ht : t ∈ windowTimes (max r r') R
  · obtain ⟨h1, h2⟩ := (windowTimes_inter hr hr' R).1 ht
    have ht0 : 0 < t := (sq_nonneg r).trans_lt h1.1
    have hw : 0 ≤ c * t ^ (-1 - β) := mul_nonneg hc0 (Real.rpow_nonneg ht0.le _)
    have hsum := (hs t ht0 x y).mul_left (c * t ^ (-1 - β))
    have e (z : X) : heatVec p c β R r x (t, z) * heatVec p c β R r' y (t, z) = c * t ^ (-1 - β) * (p (t / 2) (x - z) * p (t / 2) (y - z)) := by
      simp only [heatVec, indicator_of_mem h1, indicator_of_mem h2]
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hw]
    simp_rw [e]
    rw [indicator_of_mem ht, ← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg hw (mul_nonneg (h0 _ (by positivity) _) (h0 _ (by positivity) _))) hsum.summable,
      hsum.tsum_eq]
    congr 1
    ring
  · rw [indicator_of_notMem ht]
    have e (z : X) : heatVec p c β R r x (t, z) * heatVec p c β R r' y (t, z) = 0 := by
      rw [windowTimes_inter hr hr', not_and_or] at ht
      rcases ht with h | h
      · simp only [heatVec, indicator_of_notMem h, zero_mul]
      · simp only [heatVec, indicator_of_notMem h, mul_zero]
    simp only [e, ENNReal.ofReal_zero, tsum_zero]

variable (hβ : 0 < β) (hc0 : 0 ≤ c) (hc : ∀ x, Continuous fun t => p t x) (h0 : ∀ t, 0 ≤ t → ∀ x, 0 ≤ p t x) (h1 : ∀ t, 0 ≤ t → ∀ x, p t x ≤ 1)
  (hs : ∀ t, 0 < t → ∀ x y, HasSum (fun z => p (t / 2) (x - z) * p (t / 2) (y - z)) (p t (x - y)))
include hβ hc0 hc h0 h1 hs

private theorem integral_heatVec (R : ℝ≥0∞) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (x y : X) :
    Integrable (fun q => heatVec p c β R r x q * heatVec p c β R r' y q) ((volume : Measure ℝ).prod Measure.count) ∧
    ∫ q, heatVec p c β R r x q * heatVec p c β R r' y q ∂((volume : Measure ℝ).prod Measure.count) =
      c * ∫ t in windowTimes (max r r') R, p t (x - y) * t ^ (-1 - β) := by
  have hm : 0 < max r r' ^ 2 := pow_pos (hr.trans_le (le_max_left _ _)) 2
  have hi := ((integrableOn_heatWeight hβ hc h0 h1 hm (x - y)).mono_set (windowTimes_subset _ R)).const_mul c
  have hn : 0 ≤ᵐ[volume.restrict (windowTimes (max r r') R)] fun t => c * (p t (x - y) * t ^ (-1 - β)) :=
    (ae_restrict_iff' (measurableSet_windowTimes _ R)).mpr (.of_forall fun t ht => by
      have ht0 : 0 ≤ t := (hm.trans ht.1).le
      exact mul_nonneg hc0 (mul_nonneg (h0 t ht0 _) (Real.rpow_nonneg ht0 _)))
  have hl := lintegral_heatVec (β := β) hc0 hc h0 hs R hr hr' x y
  have hm' := ((measurable_heatVec (c := c) (β := β) hc R r x).mul (measurable_heatVec (c := c) (β := β) hc R r' y)).aestronglyMeasurable
    (μ := (volume : Measure ℝ).prod Measure.count)
  have hn' : 0 ≤ᵐ[(volume : Measure ℝ).prod Measure.count] fun q => heatVec p c β R r x q * heatVec p c β R r' y q :=
    .of_forall fun q => mul_nonneg (heatVec_nonneg h0 R r x q) (heatVec_nonneg h0 R r' y q)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hl
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm' hn').1 (hl ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn' hm', hl, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), integral_const_mul]

omit [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] hs in
/-- The entry of `D_{r,R}` on the diagonal is locally Lipschitz in `r`. -/
private theorem window_sub_le (R : ℝ≥0∞) {m s t : ℝ} (hm : 0 < m) (hs : m ≤ s) (hst : s ≤ t) :
    c * (∫ u in windowTimes s R, p u 0 * u ^ (-1 - β)) - c * (∫ u in windowTimes t R, p u 0 * u ^ (-1 - β)) ≤ c * ((m ^ 2) ^ (-1 - β) * (t ^ 2 - s ^ 2)) := by
  have hs0 : 0 < s := hm.trans_le hs
  have hsq : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0.le hst 2
  have hsub : windowTimes t R ⊆ windowTimes s R := fun u hu => ⟨hsq.trans_lt hu.1, hu.2⟩
  have hd : windowTimes s R \ windowTimes t R ⊆ Ioc (s ^ 2) (t ^ 2) := fun u hu => ⟨hu.1.1, not_lt.1 fun h => hu.2 ⟨h, hu.1.2⟩⟩
  have hi := (integrableOn_heatWeight hβ hc h0 h1 (pow_pos hs0 2) (0 : X)).mono_set (windowTimes_subset s R)
  rw [← mul_sub, ← setIntegral_sdiff (measurableSet_windowTimes t R) hi hsub]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hc0
  have hfin : volume (windowTimes s R \ windowTimes t R) < ⊤ := (measure_mono hd).trans_lt measure_Ioc_lt_top
  refine (norm_setIntegral_le_of_norm_le_const (f := fun u => p u 0 * u ^ (-1 - β)) (C := (m ^ 2) ^ (-1 - β)) hfin fun u hu => ?_).trans ?_
  · have hmu : m ^ 2 ≤ u := (pow_le_pow_left₀ hm.le hs 2).trans hu.1.1.le
    have hu0 : 0 < u := (pow_pos hm 2).trans_le hmu
    rw [Real.norm_of_nonneg (mul_nonneg (h0 u hu0.le 0) (Real.rpow_nonneg hu0.le _))]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (h1 u hu0.le 0)).trans (Real.rpow_le_rpow_of_nonpos (pow_pos hm 2) hmu (by linarith))
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sq_nonneg m) _)
    refine (measureReal_mono hd measure_Ioc_lt_top.ne).trans ?_
    rw [Real.volume_real_Ioc_of_le hsq]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- The noise with the covariance `c ∫ p_t(x - y) t^{-1-β} dt` over the times `max(r,r')² < t ≤ R²`. -/
theorem exists_heatNoise (R : ℝ≥0∞) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ζ : ℝ → Ω → X → ℝ), IsProbabilityMeasure P ∧ (∀ r, Measurable (ζ r)) ∧
      IsGaussianNoise (chainLengths R) (fun r r' x y => c * ∫ t in windowTimes (max r r') R, p t (x - y) * t ^ (-1 - β)) ζ P := by
  let instHeatNoiseSites : MeasurableSpace X := ⊤
  have instHeatNoiseSingletons : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let μ : Measure (ℝ × X) := (volume : Measure ℝ).prod Measure.count
  have hint (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r') (x y : X) := integral_heatVec hβ hc0 hc h0 h1 hs R hr hr' x y
  have hL (r : ℝ) (x : X) (hr : 0 < r) : MemLp (heatVec p c β R r x) 2 μ := by
    rw [memLp_two_iff_integrable_sq (measurable_heatVec hc R r x).aestronglyMeasurable]
    simpa only [pow_two] using (hint r r hr hr x x).1
  let v : ℝ → X → Lp ℝ 2 μ := fun r x => if hr : 0 < r then (hL r x hr).toLp _ else 0
  have hv (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r') (x y : X) : ⟪v r x, v r' y⟫_ℝ = c * ∫ t in windowTimes (max r r') R, p t (x - y) * t ^ (-1 - β) := by
    rw [← (hint r r' hr hr' x y).2, L2.inner_def]
    simp only [v, dite_eq_left hr, dite_eq_left hr']
    refine integral_congr_ae ?_
    filter_upwards [(hL r x hr).coeFn_toLp, (hL r' y hr').coeFn_toLp] with q h h'
    rw [h, h', RCLike.inner_apply, conj_trivial, mul_comm]
  have hord (x : X) {m s t : ℝ} (hm : 0 < m) (hms : m ≤ s) (hst : s ≤ t) : ‖v s x - v t x‖ ^ 2 ≤ c * ((m ^ 2) ^ (-1 - β) * (t ^ 2 - s ^ 2)) := by
    have hs0 := hm.trans_le hms
    have ht0 := hs0.trans_le hst
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hv s s hs0 hs0, hv s t hs0 ht0, hv t t ht0 ht0, max_self, max_self,
      max_eq_right hst, sub_self]
    linarith [window_sub_le hβ hc0 hc h0 h1 R hm hms hst]
  have instHeatNoiseExponent : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have instHeatNoiseSeparable : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := inferInstance
  refine exists_noise v _ (chainLengths R) (fun r hr => hr.1) (fun r hr r' hr' x y => hv r r' hr.1 hr'.1 x y) fun x a ha => ?_
  have hw : 0 ≤ ((a / 2) ^ 2) ^ (-1 - β) := Real.rpow_nonneg (sq_nonneg _) _
  refine ⟨a / 2, by positivity, c * ((a / 2) ^ 2) ^ (-1 - β) * (3 * a), by positivity, fun s t _ _ hsa hta => ?_⟩
  rw [abs_lt] at hsa hta
  have key {s t : ℝ} (h2 : a / 2 ≤ s) (h3 : t ≤ 3 * a / 2) (hst : s ≤ t) : ‖v s x - v t x‖ ^ 2 ≤ c * ((a / 2) ^ 2) ^ (-1 - β) * (3 * a) * |s - t| := by
    refine (hord x (by positivity) h2 hst).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), mul_assoc, mul_assoc]
    gcongr
    nlinarith only [mul_le_mul_of_nonneg_right (show t + s ≤ 3 * a by linarith) (sub_nonneg.2 hst)]
  rcases le_total s t with h | h
  · exact key (by linarith) (by linarith) h
  · rw [norm_sub_rev, abs_sub_comm]
    exact key (by linarith) (by linarith) h

end Heat

end Phi44Eps.Proofs.ChainExists

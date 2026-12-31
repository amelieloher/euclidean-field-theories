module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.SampledInterval.Average
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probability estimates for the exterior prediction

Markov's inequality is averaged over the forecast run. A choice in a
countable family determined by the exterior retains a uniform probability
bound on the independent interior event.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

/-- Select a test from a countable family using a σ-field independent of the tests. -/
public theorem forecastTwo_freeze_selection
    {Ω J : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {j : Ω → J} (hj : Measurable[m] j)
    (E : J → Set Ω) {R : J → MeasurableSpace Ω}
    (hR : ∀ l, Indep m (R l) P)
    (hE : ∀ l, ∃ E', MeasurableSet[R l] E' ∧ E l =ᵐ[P] E')
    {e : ℝ≥0∞} (he : ∀ l, P (E l) ≤ e) :
    P {ω | ω ∈ E (j ω)} ≤ e := by
  let : MeasurableSpace Ω := mΩ
  let A (l : J) := j ⁻¹' {l}
  have hA (l : J) : MeasurableSet[m] (A l) := hj (measurableSet_singleton _)
  have hAm (l : J) : MeasurableSet (A l) := hm _ (hA l)
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro l l' hne
    exact (Set.disjoint_singleton.mpr hne).preimage j
  have ha : (⋃ l, A l) = univ := by
    ext ω
    simp only [A, mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨j ω, rfl⟩
  have hc : {ω | ω ∈ E (j ω)} = ⋃ l, A l ∩ E l := by
    ext ω
    simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨j ω, rfl, h⟩, fun ⟨l, hl, h⟩ => hl ▸ h⟩
  rw [hc]
  calc
    _ ≤ ∑' l, P (A l ∩ E l) := measure_iUnion_le _
    _ ≤ ∑' l, P (A l) * e := by
      apply ENNReal.tsum_le_tsum
      intro l
      obtain ⟨E', hmE, hae⟩ := hE l
      rw [Box.indep_inter (hR l) (hA l) hmE (ae_eq_refl _) hae]
      gcongr
      exact he l
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← measure_iUnion hAd hAm, ha, measure_univ, one_mul]

/-- Run-averaged Markov bound, with integrability at every location in the run. -/
public theorem forecastTwo_average_markov {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a n : ℕ}
    {F : ℕ → Ω → ℝ} (hF : ∀ k ∈ Finset.Ico a (a + n), Integrable (F k) P)
    (hF0 : ∀ k ∈ Finset.Ico a (a + n), ∀ᵐ ω ∂P, 0 ≤ F k ω)
    {u : ℝ} (hu : 0 < u) {B : ℝ}
    (hB : runAverage a n (fun k => ∫ ω, F k ω ∂P) ≤ B) :
    runAverage a n (fun k => P.real {ω | u < F k ω}) ≤ B / u := by
  have hstep (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) :
      P.real {ω | u < F k ω} * u ≤ ∫ ω, F k ω ∂P := by
    have H := mul_meas_ge_le_integral_of_nonneg (hF0 k hk) (hF k hk) u
    rw [mul_comm] at H
    have Hle : P.real {ω | u < F k ω} ≤ P.real {ω | u ≤ F k ω} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (by
        intro ω hω
        exact (show u < F k ω from hω).le))
    exact (mul_le_mul_of_nonneg_right Hle hu.le).trans H
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep)
    (inv_nonneg.mpr (by positivity : 0 ≤ (n : ℝ)))
  simp only [← Finset.sum_mul, ← mul_assoc] at hs
  change runAverage a n (fun k => P.real {ω | u < F k ω}) * u ≤
    runAverage a n (fun k => ∫ ω, F k ω ∂P) at hs
  exact (le_div_iff₀ hu).mpr (hs.trans hB)

/-- The probability of a low normalized height at an endpoint pair selected
from outside the active slab. -/
public theorem forecastTwo_attachment_tail
    {Ω J : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v a b h u : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hab : a + 2 ≤ b)
    (hh : 0 < h) (hsize : hatGrowthSize η d v P ξ (b - a) ≤ h) (hu : 0 < u)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hind : Indep m (noiseSigma ξ (timeSlab (a + 1) (b - 1))) P)
    {j : Ω → J} (hj : Measurable[m] j) (x y : J → Plane) :
    P {ω | twoEndedHeight η d v ξ a b (x (j ω)) (y (j ω)) ω <
      @velocity η d v Ω mΩ P ξ * (b - a) - (1 + u) * h} ≤ ENNReal.ofReal (1 / u ^ 2) := by
  let : MeasurableSpace Ω := mΩ
  let t := b - a
  let L := velocity η d v P ξ * t - (1 + u) * h
  let F := twoEndedHeight η d v ξ 0 t 0 0
  have hF : MemLp F 2 P := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top
    Ω P ξ hξ.toIsWhiteNoise 0 t (by dsimp [t]; linarith) 0 0 2 (by norm_num)
  have hD : 1 + deficit η d v P ξ t ≤ h := (le_max_right _ _).trans hsize
  have hmean : velocity η d v P ξ * t - h ≤ ∫ ω, F ω ∂P := by
    change 1 + (velocity η d v P ξ * t - ∫ ω, F ω ∂P) ≤ h at hD
    linarith
  have hsd := (le_max_left (twoEndedGrowthSize η d v P ξ t) _).trans hsize
  change 1 + Real.sqrt (variance F P) ≤ h at hsd
  have hvar : variance F P ≤ h ^ 2 := by
    have H : (Real.sqrt (variance F P)) ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
    rwa [Real.sq_sqrt (variance_nonneg F P)] at H
  have hlow : P {ω | F ω < L} ≤ ENNReal.ofReal (1 / u ^ 2) := by
    have hsub : {ω | F ω < L} ⊆ {ω | u * h ≤ |F ω - ∫ w, F w ∂P|} := by
      intro ω hω
      have hx : F ω < L := hω
      apply (neg_le_abs (F ω - ∫ w, F w ∂P)).trans'
      dsimp only [L] at hx
      linarith only [hx, hmean]
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hF (mul_pos hu hh)).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ h ^ 2 / (u * h) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = _ := by rw [mul_pow]; field_simp [hu.ne', hh.ne']
  let E (l : J) := {ω | twoEndedHeight η d v ξ a b (x l) (y l) ω < L}
  refine forecastTwo_freeze_selection hm hj E (fun _ => hind) ?_ ?_
  · intro l
    obtain ⟨f, hf, he⟩ := Box.exists_version (η := η) (d := d) (v := v)
      hd hv hξ hab (x l) (y l)
    refine ⟨{ω | f ω < L}, measurableSet_lt hf measurable_const, ?_⟩
    filter_upwards [he] with ω hw
    simp only [E, mem_ofPred_eq, hw]
  · intro l
    exact (Box.height_event_law (η := η) (d := d) (v := v) hd hv le_top
      hξ.toIsWhiteNoise hab (x l) (y l) (S := Iio L) measurableSet_Iio).trans_le hlow

end KPZ

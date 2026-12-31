module

public import KPZ.Defs.Sec09b.OneInterval
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Translation on one time slab

The test-function pullback of the abrupt translation in
Section 9.4 preserves white noise, fixes exterior tests, and carries
a test on an interior set to its spatially translated support.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Decorrelation

public noncomputable section

/-- The spatial skew translation that defines the abrupt shift. -/
@[expose] def slabMap (a b : ℝ) (x : Plane) : ℝ × Plane → ℝ × Plane :=
  spaceTimeShift ⊤ 0 ((Icc a b).indicator fun _ => x)

/-- Pullback of a test function by the spatial skew translation. -/
@[expose] def shiftTest (a b : ℝ) (x : Plane) (h : NoiseSpace ⊤) : NoiseSpace ⊤ :=
  noisePullback ⊤ ⊤ (slabMap a b x) 1 h

theorem slabMap_preserving (a b : ℝ) (x : Plane) :
    MeasurePreserving (slabMap a b x) (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤) := by
  obtain ⟨hm, he⟩ := (spaceTimeMaps ⊤ ENNReal.zero_lt_top).1 0
    ((Icc a b).indicator fun _ => x) (measurable_const.indicator measurableSet_Icc)
  exact ⟨hm, he⟩

theorem slabMap_apply (a b : ℝ) (x : Plane) (p : ℝ × Plane) :
    slabMap a b x p = (p.1, p.2 + (Icc a b).indicator (fun _ => x) p.1) := by
  simp [slabMap, spaceTimeShift, torusRep]

theorem shiftTest_ae (a b : ℝ) (x : Plane) (h : NoiseSpace ⊤) :
    ⇑(shiftTest a b x h) =ᵐ[spaceTimeMeasure ⊤] h ∘ slabMap a b x := by
  have hm := (Lp.memLp h).comp_measurePreserving (slabMap_preserving a b x)
  have hm' : MemLp (fun p => 1 * h (slabMap a b x p)) 2 (spaceTimeMeasure ⊤) := by
    simpa only [one_mul, Function.comp_def] using hm
  rw [shiftTest, noisePullback, dite_eq_left hm']
  simpa only [one_mul, Function.comp_def] using hm'.coeFn_toLp

theorem shiftTest_off {a b : ℝ} (x : Plane) {h : NoiseSpace ⊤}
    (hh : SupportedIn h (timeSlab a b)ᶜ) : shiftTest a b x h = h := by
  have hmap := slabMap_preserving a b x
  have hs : ∀ p : ℝ × Plane, slabMap a b x p ∈ timeSlab a b ↔ p ∈ timeSlab a b := by
    intro p
    rw [slabMap_apply]
    simp [timeSlab]
  apply Lp.ext
  filter_upwards [shiftTest_ae a b x h, hh,
    hmap.quasiMeasurePreserving.ae (show ∀ᵐ p ∂spaceTimeMeasure ⊤,
      p ∉ (timeSlab a b)ᶜ → h p = 0 from hh)]
    with p hp hzero hzero'
  rw [hp, Function.comp_apply]
  by_cases hmem : p ∈ timeSlab a b
  · rw [hzero (notMem_compl_iff.mpr hmem), hzero' (notMem_compl_iff.mpr ((hs p).2 hmem))]
  · have hnot : p.1 ∉ Icc a b := fun h => hmem ⟨h, mem_univ _⟩
    rw [slabMap_apply, indicator_of_notMem hnot, add_zero]

theorem shiftTest_support {a b : ℝ} (x : Plane) {U : Set Plane} {h : NoiseSpace ⊤}
    (hh : SupportedIn h (Icc a b ×ˢ U)) :
    SupportedIn (shiftTest a b x h) (Icc a b ×ˢ ((· + x) ⁻¹' U)) := by
  have hh' : ∀ᵐ p ∂spaceTimeMeasure ⊤, p ∉ Icc a b ×ˢ U → h p = 0 := hh
  filter_upwards [shiftTest_ae a b x h, (slabMap_preserving a b x).quasiMeasurePreserving.ae hh']
    with p hp hzero hmem
  rw [hp, Function.comp_apply]
  apply hzero
  rw [slabMap_apply]
  intro hin
  have ht := hin.1
  apply hmem
  refine ⟨ht, ?_⟩
  have hx := hin.2
  rwa [indicator_of_mem ht] at hx

theorem regular_abruptShift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (a b : ℝ) (x : Plane) : IsRegularWhiteNoise ⊤ (abruptShift ξ a b x) P := by
  have hmap := slabMap_preserving a b x
  have hscale : (spaceTimeMeasure ⊤).map (slabMap a b x) =
      ENNReal.ofReal ((1 : ℝ) ^ 2)⁻¹ • spaceTimeMeasure ⊤ := by
    simpa using hmap.map_eq
  exact (mapNoise_isWhiteNoise ⊤ ⊤ _ 1 hmap.measurable one_ne_zero hscale
    Ω P ξ hξ.toIsWhiteNoise).2.1 hξ

private theorem measurable_slabMap (a b : ℝ) :
    Measurable (fun p : Plane × (ℝ × Plane) => slabMap a b p.1 p.2) := by
  have ht : Measurable (fun p : Plane × (ℝ × Plane) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have hz : Measurable (fun p : Plane × (ℝ × Plane) =>
      (Icc a b).indicator (fun _ => p.1) p.2.1) := by
    convert measurable_fst.indicator (ht (measurableSet_Icc (a := a) (b := b))) using 1
    funext p
    by_cases h : p.2.1 ∈ Icc a b <;> simp [h]
  have hs : Measurable (fun p : Plane × (ℝ × Plane) => p.2.2) :=
    measurable_snd.comp measurable_snd
  simpa only [slabMap_apply, Pi.add_apply] using ht.prodMk (hs.add hz)

theorem measurable_shiftTest (a b : ℝ) (h : NoiseSpace ⊤) :
    Measurable (fun x => shiftTest a b x h) := by
  have : SigmaFinite (spaceTimeMeasure ⊤) := by
    unfold spaceTimeMeasure
    infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (NoiseSpace ⊤) := Lp.SecondCountableTopology
  have hd (k : NoiseSpace ⊤) : Measurable (fun x => dist (shiftTest a b x h) k ^ 2) := by
    have hh := (Lp.aestronglyMeasurable h).aemeasurable
    have hk := (Lp.aestronglyMeasurable k).aemeasurable
    let W (p : Plane × (ℝ × Plane)) := (hh.mk h (slabMap a b p.1 p.2) - hk.mk k p.2) ^ 2
    have hW : Measurable W :=
      ((hh.measurable_mk.comp (measurable_slabMap a b)).sub
        (hk.measurable_mk.comp measurable_snd)).pow_const 2
    have he (x : Plane) : dist (shiftTest a b x h) k ^ 2 =
        ∫ p, W (x, p) ∂spaceTimeMeasure ⊤ := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (shiftTest a b x h) k, shiftTest_ae a b x h,
        (slabMap_preserving a b x).quasiMeasurePreserving.ae hh.ae_eq_mk, hk.ae_eq_mk]
        with p hsub hsh hhm hkm
      rw [hsub, Pi.sub_apply, hsh, Function.comp_apply, hhm, hkm]
      simp [W, pow_two]
    simp_rw [he]
    exact hW.stronglyMeasurable.integral_prod_right'.measurable
  apply measurable_of_isOpen
  intro U hU
  let I := {p : NoiseSpace ⊤ × ℝ // 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ U}
  have hcover : (⋃ p : I, Metric.ball p.1.1 p.1.2) = U := by
    refine iUnion_subset (fun p => p.2.2) |>.antisymm ?_
    intro k hk
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU k hk
    exact mem_iUnion.2 ⟨⟨(k, r), hr, hsub⟩, Metric.mem_ball_self hr⟩
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : I => Metric.ball p.1.1 p.1.2) (fun _ => Metric.isOpen_ball)
  rw [← hcover, ← hTU, preimage_iUnion₂]
  refine MeasurableSet.biUnion hT ?_
  rintro ⟨⟨k, r⟩, hr, _⟩ _
  have he : (fun x => shiftTest a b x h) ⁻¹' Metric.ball k r =
      (fun x => dist (shiftTest a b x h) k ^ 2) ⁻¹' Iio (r ^ 2) := by
    ext x
    exact (sq_lt_sq₀ dist_nonneg hr.le).symm
  rw [he]
  exact hd k measurableSet_Iio

end

end KPZ.Decorrelation

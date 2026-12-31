module

public import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Lower medians of conditional profiles

Use the lower median as in Steps 1 and 2 of the proof of Lemma 9.15.
The order and measurability properties allow the same median to be used in
the original law, the redraw law and the shear comparison.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Room

variable {Ω : Type} [MeasurableSpace Ω]

/-- The first point where the distribution function reaches one half. -/
@[expose] public noncomputable def lowerMedian (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  sInf {z | 1 / 2 ≤ P.real {ω | Y ω ≤ z}}

private theorem medianSet_bounds (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) :
    BddBelow {z | 1 / 2 ≤ P.real {ω | Y ω ≤ z}} ∧
      {z | 1 / 2 ≤ P.real {ω | Y ω ≤ z}}.Nonempty := by
  let μ := P.map Y
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.map Y))
  have he (z : ℝ) : cdf μ z = P.real {ω | Y ω ≤ z} := by
    rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]
    rfl
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  refine ⟨⟨a, fun z hz => ?_⟩, ⟨b, ?_⟩⟩
  · by_contra! hza
    have hh := monotone_cdf μ hza.le
    change 1 / 2 ≤ P.real {ω | Y ω ≤ z} at hz
    rw [he] at hh
    exact (not_le_of_gt ha) (hz.trans hh)
  · change 1 / 2 ≤ P.real {ω | Y ω ≤ b}
    rw [← he]
    exact (show 1 / 2 < cdf μ b from hb).le

/-- Sublevel probability is at least one half precisely at or above the lower median. -/
public theorem lowerMedian_le_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (z : ℝ) :
    lowerMedian P Y ≤ z ↔ 1 / 2 ≤ P.real {ω | Y ω ≤ z} := by
  obtain ⟨hb, hn⟩ := medianSet_bounds P hY
  refine ⟨fun hz => ?_, fun h => csInf_le hb h⟩
  let μ := P.map Y
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.map Y))
  have he (u : ℝ) : cdf μ u = P.real {ω | Y ω ≤ u} := by
    rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]
    rfl
  rw [← he]
  apply ge_of_tendsto ((cdf μ).right_continuous z |>.mono Ioi_subset_Ici_self)
  filter_upwards [self_mem_nhdsWithin (s := Ioi z)] with u hu
  obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hb hn).mp (hz.trans_lt hu)
  change 1 / 2 ≤ P.real {ω | Y ω ≤ v} at hv
  rw [← he] at hv
  exact hv.trans (monotone_cdf μ hvu.le)

/-- The probability above the lower median is at least one half. -/
public theorem lowerMedian_half_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) : 1 / 2 ≤ P.real {ω | lowerMedian P Y ≤ Y ω} := by
  let m := lowerMedian P Y
  let E (q : {q : ℚ // (q : ℝ) < m}) : Set Ω := {ω | Y ω ≤ (q.1 : ℝ)}
  have hE : {ω | Y ω < m} = ⋃ q, E q := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => let ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h; ⟨⟨q, hq₂⟩, hq₁.le⟩,
      fun ⟨q, hq⟩ => (show Y ω ≤ (q.1 : ℝ) from hq).trans_lt q.2⟩
  have hm : Monotone E := fun q q' h ω hw =>
    (show Y ω ≤ (q.1 : ℝ) from hw).trans (by exact_mod_cast h)
  have hb : ∀ q, P (E q) ≤ ENNReal.ofReal (1 / 2) := by
    intro q
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mpr
    exact le_of_lt (lt_of_not_ge (fun h => (not_le_of_gt q.2)
      ((lowerMedian_le_iff P hY _).mpr h)))
  have hb' : P.real {ω | Y ω < m} ≤ 1 / 2 := by
    rw [measureReal_def, hE, hm.measure_iUnion, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le hb)
  change 1 / 2 ≤ P.real {ω | m ≤ Y ω}
  have he : {ω | m ≤ Y ω} = {ω | Y ω < m}ᶜ := by
    ext ω
    change m ≤ Y ω ↔ ¬ Y ω < m
    exact not_lt.symm
  rw [he, probReal_compl_eq_one_sub (measurableSet_lt hY measurable_const)]
  linarith

/-- The lower median respects almost sure order. -/
public theorem lowerMedian_mono_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (h : X ≤ᵐ[P] Y) :
    lowerMedian P X ≤ lowerMedian P Y := by
  rw [lowerMedian_le_iff P hX]
  exact ((lowerMedian_le_iff P hY _).mp le_rfl).trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (by
    filter_upwards [h] with ω hw
    exact fun hy => hw.trans hy)))

/-- Deterministic additive shifts translate the lower median. -/
public theorem lowerMedian_add_const (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (a : ℝ) :
    lowerMedian P (fun ω => Y ω + a) = lowerMedian P Y + a := by
  apply eq_of_forall_ge_iff
  intro z
  rw [lowerMedian_le_iff P (hY.add_const a),
    ← le_sub_iff_add_le, lowerMedian_le_iff P hY]
  have he : {ω | Y ω + a ≤ z} = {ω | Y ω ≤ z - a} := by
    ext ω
    exact le_sub_iff_add_le.symm
  rw [he]

/-- Lower medians of measurable profiles depend measurably on the incoming data. -/
public theorem measurable_lowerMedian {A : Type} [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : A × Ω → ℝ} (hF : Measurable F) :
    Measurable fun a => lowerMedian P (fun ω => F (a, ω)) := by
  apply measurable_of_Iio
  intro x
  have he : (fun a => lowerMedian P (fun ω => F (a, ω))) ⁻¹' Iio x =
      ⋃ q : ℚ, {a | (q : ℝ) < x ∧ 1 / 2 ≤ P.real {ω | F (a, ω) ≤ (q : ℝ)}} := by
    ext a
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro ha
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn ha
      exact ⟨q, hq₂, (lowerMedian_le_iff P (hF.comp measurable_prodMk_left) _).mp hq₁.le⟩
    · rintro ⟨q, hq₁, hq₂⟩
      exact ((lowerMedian_le_iff P (hF.comp measurable_prodMk_left) _).mpr hq₂).trans_lt hq₁
  rw [he]
  refine MeasurableSet.iUnion fun q => ?_
  have hq : MeasurableSet {p : A × Ω | F p ≤ (q : ℝ)} :=
    measurableSet_le hF measurable_const
  have hm : Measurable (fun a => P.real {ω | F (a, ω) ≤ (q : ℝ)}) :=
    (measurable_measure_prodMk_left hq).ennreal_toReal
  by_cases hqx : (q : ℝ) < x
  · simpa only [hqx, true_and] using measurableSet_le measurable_const hm
  · simp only [hqx, false_and, ofPred_false]
    exact MeasurableSet.empty

/-- Lower medians commute with increasing limits of real profiles. -/
public theorem lowerMedian_iSup_of_monotone (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (F i)) (hmono : ∀ ω, Monotone fun i => F i ω)
    (hb : ∀ ω, BddAbove (range fun i => F i ω)) :
    Tendsto (fun i => lowerMedian P (F i)) atTop
      (𝓝 (lowerMedian P (fun ω => ⨆ i, F i ω))) := by
  let m := fun i => lowerMedian P (F i)
  let Y : Ω → ℝ := fun ω => ⨆ i, F i ω
  have hY : Measurable Y := Measurable.iSup hm
  have hm₀ : Monotone m := fun i j hij =>
    lowerMedian_mono_ae P (hm i) (hm j) (ae_of_all _ fun ω => hmono ω hij)
  have hby i : m i ≤ lowerMedian P Y :=
    lowerMedian_mono_ae P (hm i) hY (ae_of_all _ fun ω => le_ciSup (hb ω) i)
  have hbm : BddAbove (range m) := ⟨lowerMedian P Y, forall_mem_range.mpr hby⟩
  have he : lowerMedian P Y = ⨆ i, m i := by
    refine le_antisymm ?_ (ciSup_le hby)
    rw [lowerMedian_le_iff P hY]
    let E : ℕ → Set Ω := fun i => {ω | F i ω ≤ ⨆ j, m j}
    have hE : {ω | Y ω ≤ ⨆ j, m j} = ⋂ i, E i := by
      ext ω
      simp only [E, Y, mem_ofPred_eq, mem_iInter, ciSup_le_iff (hb ω)]
    rw [hE, measureReal_def]
    have hEm : Antitone E :=
      fun i j hij ω hw => (hmono ω hij).trans hw
    rw [hEm.measure_iInter (fun i => (measurableSet_le (hm i) measurable_const).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hfin : (⨅ i, P (E i)) ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top P (E 0)) (iInf_le (fun i => P (E i)) 0)
    apply ENNReal.toReal_mono hfin
    apply le_iInf
    intro i
    have h := (lowerMedian_le_iff P (hm i) _).mp (le_ciSup hbm i)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr h
  rw [he]
  exact tendsto_atTop_ciSup hm₀ hbm

end KPZ.Room

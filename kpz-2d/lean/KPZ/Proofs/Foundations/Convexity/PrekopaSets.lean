module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Prékopa–Leindler, first part: the layer-cake formula and one-dimensional Brunn–Minkowski

Adapted from `PDE.PrekopaLeindlerProof` in
https://github.com/scottnarmstrong/EllipticRegularityLean (files `LayerCake` and `OneDimSets`).
The layer-cake formula
`∫⁻ f ∂μ = ∫⁻ t in Ioi 0, μ {x | ofReal t < f x}` holds for measurable `[0,∞]`-valued `f`. For
nonempty measurable `A, B ⊆ ℝ`, `|A| + |B| ≤ |A + B|`, first for compact sets by translating them
so that they touch at one point, then by inner regularity, and finally in the weighted form
`l |A| + (1 - l) |B| ≤ |l A + (1 - l) B|`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace KPZ.Foundations.PrekopaLeindler

open MeasureTheory Set
open scoped ENNReal

/-- The one-variable layer: `∫⁻ t in Ioi 0, 1[t < c] = c`. -/
theorem lintegral_Ioi_indicator_lt (c : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < c}.indicator 1 t = c := by
  have hS : MeasurableSet {t : ℝ | ENNReal.ofReal t < c} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [lintegral_indicator_one hS, Measure.restrict_apply hS]
  rcases eq_or_ne c ∞ with rfl | hc
  · have : {t : ℝ | ENNReal.ofReal t < ∞} ∩ Ioi 0 = Ioi 0 := by
      ext t; simp
    rw [this]; simp
  · have : {t : ℝ | ENNReal.ofReal t < c} ∩ Ioi 0 = Ioo 0 c.toReal := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le hc).1 h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h2.le hc).2 h1, h2⟩
    rw [this, Real.volume_Ioo]; simp [hc]

/-- Layer-cake formula for `[0,∞]`-valued measurable functions. -/
theorem lintegral_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  have hS : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (by fun_prop) (hf.comp measurable_fst)
  have hmeas : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      {t : ℝ | ENNReal.ofReal t < f x}.indicator (1 : ℝ → ℝ≥0∞) t) := by
    have h2 := (measurable_const (a := (1 : ℝ≥0∞)) : Measurable fun _ : α × ℝ => (1 : ℝ≥0∞)).indicator hS
    convert h2 using 1
    ext p
    simp [Set.indicator, Function.uncurry]
  calc ∫⁻ x, f x ∂μ
      = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < f x}.indicator 1 t) ∂μ := by
        congr 1; ext x; exact (lintegral_Ioi_indicator_lt (f x)).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ x, {t : ℝ | ENNReal.ofReal t < f x}.indicator 1 t ∂μ) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = _ := by
        congr 1; ext t
        have hT : MeasurableSet {x | ENNReal.ofReal t < f x} :=
          measurableSet_lt measurable_const hf
        have : (fun x => {t' : ℝ | ENNReal.ofReal t' < f x}.indicator (1 : ℝ → ℝ≥0∞) t) =
            {x | ENNReal.ofReal t < f x}.indicator 1 := by
          ext x; simp [Set.indicator]
        rw [this, lintegral_indicator_one hT]

/-- Layer-cake formula on `ℝ` with Lebesgue measure. -/
theorem lintegral_eq_lintegral_volume_lt {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ t in Ioi (0 : ℝ), volume {x | ENNReal.ofReal t < f x} :=
  lintegral_eq_lintegral_meas_lt hf

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- One-dimensional Brunn--Minkowski for compact sets. -/
theorem volume_add_compact {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K + volume L ≤ volume (K + L) := by
  have ha : sSup K ∈ K := hK.sSup_mem hKne
  have hb : sInf L ∈ L := hL.sInf_mem hLne
  set a := sSup K
  set b := sInf L
  have hX : IsCompact (b +ᵥ K) := hK.vadd b
  have hY : IsCompact (a +ᵥ L) := hL.vadd a
  have hXs : b +ᵥ K ⊆ K + L := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, b, hb, by simp [add_comm]⟩
  have hYs : a +ᵥ L ⊆ K + L := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨a, ha, k, hk, rfl⟩
  have hint : volume ((b +ᵥ K) ∩ (a +ᵥ L)) = 0 := by
    refine measure_mono_null (t := {a + b}) ?_ (measure_singleton _)
    rintro z ⟨⟨k, hk, rfl⟩, ⟨l, hl, hz⟩⟩
    have h1 : k ≤ a := le_csSup hK.bddAbove hk
    have h2 : b ≤ l := csInf_le hL.bddBelow hl
    have : a + l = b + k := hz
    have : k = a := by simp only [vadd_eq_add] at *; linarith
    simp only [mem_singleton_iff, vadd_eq_add]
    rw [this, add_comm]
  have hu := measure_union_add_inter (μ := volume) (b +ᵥ K) hY.isClosed.measurableSet
  rw [hint, add_zero, measure_vadd, measure_vadd] at hu
  rw [← hu]
  exact measure_mono (union_subset hXs hYs)

/-- One-dimensional Brunn--Minkowski for nonempty measurable sets (outer measure of the sum). -/
theorem volume_add_measurable {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a0, ha0⟩ := hAne
  obtain ⟨b0, hb0⟩ := hBne
  have key : ∀ K, IsCompact K → K ⊆ A → ∀ L, IsCompact L → L ⊆ B →
      volume K + volume L ≤ volume (A + B) := by
    intro K hK hKA L hL hLB
    have h := volume_add_compact (hK.union (isCompact_singleton (x := a0)))
      (hL.union (isCompact_singleton (x := b0))) (by simp) (by simp)
    calc volume K + volume L ≤ volume (K ∪ {a0}) + volume (L ∪ {b0}) :=
          add_le_add (measure_mono subset_union_left) (measure_mono subset_union_left)
      _ ≤ volume ((K ∪ {a0}) + (L ∪ {b0})) := h
      _ ≤ _ := measure_mono (add_subset_add (union_subset hKA (by simpa))
          (union_subset hLB (by simpa)))
  have hA' : volume A = ⨆ K, ⨆ (_ : K ⊆ A ∧ IsCompact K), volume K := by
    rw [hA.measure_eq_iSup_isCompact]; simp only [iSup_and]
  have hB' : volume B = ⨆ K, ⨆ (_ : K ⊆ B ∧ IsCompact K), volume K := by
    rw [hB.measure_eq_iSup_isCompact]; simp only [iSup_and]
  rw [hA', hB']
  refine ENNReal.biSup_add_biSup_le' (p := fun K : Set ℝ => K ⊆ A ∧ IsCompact K)
    (q := fun K : Set ℝ => K ⊆ B ∧ IsCompact K) ⟨∅, empty_subset _, isCompact_empty⟩
    ⟨∅, empty_subset _, isCompact_empty⟩ ?_
  rintro K ⟨hKA, hK⟩ L ⟨hLB, hL⟩
  exact key K hK hKA L hL hLB

/-- Weighted one-dimensional Brunn--Minkowski: `l |A| + (1 - l) |B| ≤ |l A + (1 - l) B|`. -/
theorem volume_smul_add_smul {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ENNReal.ofReal l * volume A + ENNReal.ofReal (1 - l) * volume B ≤
      volume (l • A + (1 - l) • B) := by
  have h := volume_add_measurable (hA.const_smul₀ l) (hB.const_smul₀ (1 - l))
    (hAne.smul_set) (hBne.smul_set)
  have e1 : volume (l • A) = ENNReal.ofReal l * volume A := by
    rw [Measure.addHaar_smul]; simp [abs_of_pos hl0]
  have e2 : volume ((1 - l) • B) = ENNReal.ofReal (1 - l) * volume B := by
    rw [Measure.addHaar_smul]; simp [abs_of_pos (sub_pos.2 hl1)]
  rwa [e1, e2] at h

end KPZ.Foundations.PrekopaLeindler

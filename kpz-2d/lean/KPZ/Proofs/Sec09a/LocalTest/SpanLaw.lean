module

public import KPZ.Proofs.Sec09a.LocalTest.Renewal
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Recursion of the gap-span probability

Step 3 of Lemma 9.10 integrates the product of successive gap measures over a
bound on their sum. Splitting off the first coordinate relates successive terms.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

/-- The subprobability mass of sequences of gaps with sum at most `T`. -/
@[expose] public noncomputable def gapSpan (d v : ℝ) (j : ℕ) (T : ℝ) : ℝ≥0∞ :=
  Measure.pi (fun _ : Fin j => reducedGapMeasure d v) {u | (∑ i, u i) ≤ T}

public theorem gapSpan_mono (d v : ℝ) (j : ℕ) : Monotone (gapSpan d v j) :=
  fun _ _ h => measure_mono (fun _ hu => le_trans hu h)

public theorem gapSpan_measurable (d v : ℝ) (j : ℕ) : Measurable (gapSpan d v j) :=
  (gapSpan_mono d v j).measurable

public theorem gapSpan_zero_eq_one (d v T : ℝ) (hT : 0 ≤ T) : gapSpan d v 0 T = 1 := by
  have E : {u : Fin 0 → ℝ | (∑ i, u i) ≤ T} = univ := by ext u; simp [hT]
  rw [gapSpan, E, Measure.pi_empty_univ]

private theorem ae_reducedGapMeasure_mem (d v : ℝ) :
    ∀ᵐ u ∂reducedGapMeasure d v, u ∈ Ioc (0 : ℝ) (1 / 8) := by
  have hp := ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (1 / 8)))
    (μ := volume)
  have hc : gapMeasure d v ≪ volume.restrict (Ioc (0 : ℝ) (1 / 8)) :=
    withDensity_absolutelyContinuous _ _
  have h' : reducedGapMeasure d v ≪ gapMeasure d v := Measure.smul_absolutelyContinuous
  exact h'.ae_le (hc.ae_le hp)

private theorem reducedGap_isFiniteMeasure {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) :
    IsFiniteMeasure (reducedGapMeasure d v) := by
  have := gapMeasure_finite hd hv
  unfold reducedGapMeasure
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (zero_lt_one.trans_le (le_max_left _ _)))
    (measure_lt_top _ _)

/-- A sum of gaps cannot have negative duration. -/
public theorem gapSpan_eq_zero_of_neg {d v T : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (j : ℕ) (hT : T < 0) : gapSpan d v j T = 0 := by
  let μ := reducedGapMeasure d v
  let M := Measure.pi fun _ : Fin j => μ
  have := reducedGap_isFiniteMeasure hd hv
  have he (i : Fin j) : ∀ᵐ u : Fin j → ℝ ∂M, 0 ≤ u i := by
    have hc : M.map (Function.eval i) ≪ μ := by
      rw [Measure.pi_map_eval]
      exact Measure.smul_absolutelyContinuous
    have hn : ∀ᵐ u ∂μ, 0 ≤ u := (ae_reducedGapMeasure_mem d v).mono fun _ h => h.1.le
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable (measurableSet_le measurable_const measurable_id)).1
      (hc.ae_le hn)
  have hall : ∀ᵐ u ∂M, ∀ i, 0 ≤ u i := ae_all_iff.2 he
  have hzero : (∀ᵐ u : Fin j → ℝ ∂M, T < ∑ i, u i) ↔ M {u | (∑ i, u i) ≤ T} = 0 := by
    rw [ae_iff]
    simp only [not_lt]
  apply hzero.mp
  filter_upwards [hall] with u hu
  exact hT.trans_le (Finset.sum_nonneg fun i _ => hu i)

/-- Isolating the first gap shifts the cutoff for the remaining gaps by its duration. -/
public theorem gapSpan_succ {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (j : ℕ) (T : ℝ) :
    gapSpan d v (j + 1) T = ∫⁻ s, gapSpan d v j (T - s) ∂reducedGapMeasure d v := by
  let μ := reducedGapMeasure d v
  have := reducedGap_isFiniteMeasure hd hv
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ) 0
  let E : Set (ℝ × (Fin j → ℝ)) := {p | p.1 + (∑ i, p.2 i) ≤ T}
  have hE : MeasurableSet E := measurableSet_le
    (measurable_fst.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd))
    measurable_const
  have hpre : {u : Fin (j + 1) → ℝ | (∑ i, u i) ≤ T} = e ⁻¹' E := by
    ext u
    change (∑ i, u i) ≤ T ↔ u 0 + (∑ i : Fin j, u ((0 : Fin (j + 1)).succAbove i)) ≤ T
    rw [Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero]
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) => μ) 0
  change Measure.pi (fun _ : Fin (j + 1) => μ) _ = _
  rw [hpre, ← Measure.map_apply e.measurable hE, hm.map_eq, Measure.prod_apply hE]
  apply lintegral_congr
  intro s
  change (Measure.pi (fun _ : Fin j => μ)) {u : Fin j → ℝ | s + (∑ i, u i) ≤ T} = _
  unfold gapSpan
  congr 1
  ext u
  change s + (∑ i, u i) ≤ T ↔ (∑ i, u i) ≤ T - s
  constructor <;> intro h <;> linarith

end KPZ.LocalTest

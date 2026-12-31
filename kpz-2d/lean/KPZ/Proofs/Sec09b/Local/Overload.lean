module

public import KPZ.Proofs.Sec09b.Local.Trials
import KPZ.Proofs.Sec09b.Local.Regions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Conditional capped trials and the overload event of Step 2 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Countable ι]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Summing capped weights over a countable grid. In a frozen exterior with
large total weight, a finite subsum suffices for the Chebyshev bound. -/
public theorem overload_probability {H C : MeasurableSpace Ω} (hH : H ≤ mΩ)
    (hC : C ≤ mΩ) (hind : Indep H C P)
    (N : ℕ) {near : ι → Finset ι} (hN : ∀ i, (near i).card ≤ N)
    (w : ι → Ω → ℝ≥0∞) (Z : ι → Ω × Ω → ℝ)
    {cap τ κ : ℝ} (hcap : 0 ≤ cap) (hτ : 0 < τ) (hκ : 0 < κ)
    (hsmall : (N : ℝ) * cap ≤ κ ^ 2 * τ / 8)
    (hw : ∀ i, Measurable[H] (w i)) (hwcap : ∀ i ω, w i ω ≤ ENNReal.ofReal cap)
    (hZ : ∀ i, Measurable[H.prod C] (Z i))
    (hZ₀ : ∀ i p, 0 ≤ Z i p) (hZ₁ : ∀ i p, Z i p ≤ 1)
    (hmean : ∀ i ω, 0 < w i ω → κ ≤ ∫ ω', Z i (ω, ω') ∂P)
    (hpair : ∀ i j, j ∉ near i → ∀ ω, IndepFun (fun ω' => Z i (ω, ω'))
      (fun ω' => Z j (ω, ω')) P) :
    let Bad := {ω | ENNReal.ofReal τ < ∑' i, w i ω}
    let Good := {ω | ENNReal.ofReal (κ * τ / 2) <
      ∑' i, w i ω * ENNReal.ofReal (Z i (ω, ω))}
    P.real Bad ≤ 2 * P.real Good := by
  let _ : MeasurableSpace Ω := mΩ
  let Bad := {ω | ENNReal.ofReal τ < ∑' i, w i ω}
  let Trial := {p : Ω × Ω | ENNReal.ofReal (κ * τ / 2) <
    ∑' i, w i p.1 * ENNReal.ofReal (Z i p)}
  let E := Prod.fst ⁻¹' Bad ∩ Trial
  have hmBad : MeasurableSet[H] Bad := by
    let _ : MeasurableSpace Ω := H
    exact measurableSet_lt measurable_const (Measurable.tsum hw)
  have hmE : MeasurableSet[H.prod C] E := by
    let _ : MeasurableSpace (Ω × Ω) := H.prod C
    exact (measurable_fst hmBad).inter (measurableSet_lt measurable_const
      (Measurable.tsum fun i => ((hw i).comp measurable_fst).mul (hZ i).ennreal_ofReal))
  have hs (ω : Ω) (hω : ω ∈ Bad) : ENNReal.ofReal (1 / 2) ≤ P {ω' | (ω, ω') ∈ E} := by
    have hwtotal : ENNReal.ofReal τ < ∑' i, w i ω := hω
    rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hwtotal
    obtain ⟨S, hS⟩ := hwtotal
    have hfin (i : ι) : w i ω ≠ ⊤ := ne_of_lt ((hwcap i ω).trans_lt ENNReal.ofReal_lt_top)
    have hsum : (∑ i ∈ S, w i ω).toReal = ∑ i ∈ S, (w i ω).toReal :=
      ENNReal.toReal_sum fun i _ => hfin i
    have hτ' : τ < ∑ i ∈ S, (w i ω).toReal := by
      rw [← hsum, ← ENNReal.toReal_ofReal hτ.le]
      exact ENNReal.toReal_strict_mono (ENNReal.sum_ne_top.2 fun i _ => hfin i) hS
    have htrial := capped_trials S near N hN (fun i ω' => Z i (ω, ω'))
      (fun i => (w i ω).toReal) hcap hτ hκ hτ' hsmall
      (fun _ _ => ENNReal.toReal_nonneg)
      (fun i _ => by simpa only [ENNReal.toReal_ofReal hcap] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hwcap i ω))
      (fun i _ => (hZ i).comp (measurable_const.prodMk (measurable_id'' hC)))
      (fun i _ ω' => hZ₀ i (ω, ω')) (fun i _ ω' => hZ₁ i (ω, ω'))
      (fun i _ hi => hmean i ω (ENNReal.toReal_pos_iff.1 hi).1)
      (fun i _ j _ hij => hpair i j hij ω)
    apply (ENNReal.ofReal_le_ofReal htrial).trans
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    apply measure_mono
    intro ω' hω'
    refine ⟨hω, ?_⟩
    change ENNReal.ofReal (κ * τ / 2) < ∑' i, w i ω * ENNReal.ofReal (Z i (ω, ω'))
    apply lt_of_lt_of_le _ (ENNReal.sum_le_tsum S)
    have hz (i : ι) := hZ₀ i (ω, ω')
    have hsum' : (∑ i ∈ S, w i ω * ENNReal.ofReal (Z i (ω, ω'))).toReal =
        ∑ i ∈ S, (w i ω).toReal * Z i (ω, ω') := by
      rw [ENNReal.toReal_sum]
      · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hz _)]
      · exact fun i _ => ENNReal.mul_ne_top (hfin i) ENNReal.ofReal_ne_top
    have hh : κ * τ / 2 < _ := hω'
    rw [← hsum'] at hh
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
      (ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (hfin i) ENNReal.ofReal_ne_top)).2 hh
  have hlin : ENNReal.ofReal (1 / 2) * P Bad ≤ ∫⁻ ω, P {ω' | (ω, ω') ∈ E} ∂P := by
    rw [← lintegral_indicator_const (hH _ hmBad)]
    apply lintegral_mono
    intro ω
    by_cases h : ω ∈ Bad
    · simpa only [indicator_of_mem h] using hs ω h
    · rw [indicator_of_notMem h]
      exact zero_le
  have hh := hlin.trans_eq (freeze_probability hH hC hind hmE).symm
  have hle : P {ω | (ω, ω) ∈ E} ≤ P {ω | (ω, ω) ∈ Trial} :=
    measure_mono fun _ h => h.2
  have hreal := ENNReal.toReal_mono (measure_ne_top P _) (hh.trans hle)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hreal
  change _ ≤ 2 * (P {ω | (ω, ω) ∈ Trial}).toReal
  change (P Bad).toReal ≤ _
  linarith only [hreal]

end KPZ.IntervalLocal

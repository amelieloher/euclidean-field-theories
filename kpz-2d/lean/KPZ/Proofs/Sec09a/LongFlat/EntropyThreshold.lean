module

public import KPZ.Defs.Sec09a.Information
import KPZ.Proofs.Foundations.Information.Characterization
import KPZ.Proofs.Foundations.Information.LawIntegral
import KPZ.Proofs.Foundations.InformationMore.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold lists and conditional entropy

The entropy lower bound outside a list of likely values in
Step 4 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω α : Type} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] {X : Ω → α} {m : MeasurableSpace Ω}

private theorem tsum_singleton_mass (ν : Measure α) :
    (∑' a : α, ν {a}) = ν univ := by
  have he := lintegral_countable' (μ := ν) (fun _ : α => (1 : ℝ≥0∞))
  simpa only [lintegral_one, one_mul] using he.symm

private theorem finite_probabilityAtoms (ν : Measure α) (hν : ν univ = 1) {r : ℝ} (hr : 0 < r) :
    {a : α | ENNReal.ofReal r < ν {a}}.Finite := by
  have hn : (∑' a : α, ν {a}) ≠ ⊤ := by
    rw [tsum_singleton_mass ν, hν]
    exact ENNReal.one_ne_top
  exact (ENNReal.finite_const_le_of_tsum_ne_top hn (ENNReal.ofReal_pos.2 hr).ne').subset
    (fun a ha => (show ENNReal.ofReal r < ν {a} from ha).le)

private theorem entropy_integral_observed (hX : Measurable[mΩ] X) (hm : m ≤ mΩ) :
    (∫⁻ ω, (∑' a : α, ENNReal.ofReal
      (Real.negMulLog ((condLawDiscrete μ m X ω).real {a}))) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (-Real.log ((condLawDiscrete μ m X ω).real {X ω})) ∂μ := by
  obtain ⟨hprob, hq, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  let ν := condLawDiscrete μ m X
  let f (ω : Ω) (a : α) := ENNReal.ofReal (-Real.log ((ν ω).real {a}))
  have hf (a : α) : Measurable[m] fun ω => f ω a :=
    (hq {a}).ennreal_toReal.log.neg.ennreal_ofReal
  rw [← lintegral_condLawDiscrete_eval hX hm hf]
  refine lintegral_congr_ae (hprob.mono fun ω hω => ?_)
  have : IsProbabilityMeasure (ν ω) := hω
  change (∑' a : α, ENNReal.ofReal (Real.negMulLog ((ν ω).real {a}))) =
    ∫⁻ a, f ω a ∂ν ω
  rw [lintegral_countable']
  refine tsum_congr fun a => ?_
  have hp : (ν ω) {a} ≠ ⊤ := measure_ne_top _ _
  have hem : (ν ω).real {a} = ((ν ω) {a}).toReal := rfl
  change ENNReal.ofReal (Real.negMulLog ((ν ω).real {a})) = f ω a * (ν ω) {a}
  calc
    _ = ENNReal.ofReal (-Real.log ((ν ω).real {a}) * (ν ω).real {a}) := by
      congr 1
      unfold Real.negMulLog
      ring
    _ = _ := by
      rw [ENNReal.ofReal_mul' (measureReal_nonneg (μ := ν ω)), hem, ENNReal.ofReal_toReal hp]
      rfl

/-- A list of conditional masses above `r` with its entropy cost on the complement. -/
theorem conditionalThresholdList (hX : Measurable[mΩ] X) (hm : m ≤ mΩ) {r : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ K : Ω → Finset α, Measurable[m] K ∧ (∀ ω, ((K ω).card : ℝ) ≤ 1 / r) ∧
      condMutualInfo μ X m ⊥ +
          ENNReal.ofReal (-Real.log r) * μ {ω | X ω ∉ K ω} ≤ discreteEntropy μ X := by
  classical
  let ν := condLawDiscrete μ m X
  obtain ⟨hprob, hq, _⟩ := condLawDiscreteCharacterization Ω (mΩ := mΩ) μ α X hX m hm
  let K (ω : Ω) : Finset α := if h : ν ω univ = 1 then
    (finite_probabilityAtoms (ν ω) h hr).toFinset else ∅
  have hKm (ω : Ω) (a : α) : a ∈ K ω ↔ ν ω univ = 1 ∧ ENNReal.ofReal r < ν ω {a} := by
    by_cases h : ν ω univ = 1
    · simp [K, h]
    · simp [K, h]
  have hmeas : Measurable[m] K := by
    apply measurable_finset_iff.2
    intro a
    apply measurableSet_setOfPred.1
    simp only [hKm]
    exact (measurableSet_eq_fun (hq univ) measurable_const).inter
      (measurableSet_lt measurable_const (hq {a}))
  have hcard (ω : Ω) : ((K ω).card : ℝ) ≤ 1 / r := by
    by_cases h : ν ω univ = 1
    · have hsum : ∑' a : α, ν ω {a} = 1 := by
        rw [tsum_singleton_mass, h]
      have hB : ∑ a ∈ K ω, ENNReal.ofReal r ≤ 1 :=
        (Finset.sum_le_sum fun a ha => (hKm ω a).1 ha |>.2.le).trans
          ((ENNReal.sum_le_tsum (K ω)).trans_eq hsum)
      have hBR := ENNReal.toReal_mono ENNReal.one_ne_top hB
      simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hr.le, ENNReal.toReal_one] at hBR
      exact (le_div_iff₀ hr).2 hBR
    · simp only [K, h, ↓reduceDIte, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg zero_le_one hr.le
  let Outside : Set Ω := {ω | X ω ∉ K ω}
  have hout : MeasurableSet[mΩ] Outside := by
    have hh (a : α) : Measurable[mΩ] (fun ω => a ∉ K ω) :=
      (measurable_finset_notMem a).comp (hmeas.mono hm le_rfl)
    have hset : Outside = ⋃ a : α, ({ω | a ∉ K ω} ∩ X ⁻¹' {a}) := by
      ext ω
      constructor
      · intro hω
        exact mem_iUnion.2 ⟨X ω, ⟨hω, rfl⟩⟩
      · intro hω
        obtain ⟨a, ha, he⟩ := mem_iUnion.1 hω
        have hx : X ω = a := he
        exact fun h => ha (hx ▸ h)
    rw [hset]
    let _ : MeasurableSpace Ω := mΩ
    exact MeasurableSet.iUnion fun a =>
      (@measurableSet_setOfPred Ω mΩ (fun ω => a ∉ K ω)).2 (hh a) |>.inter
        (hX (measurableSet_singleton a))
  have hmass := ae_condLawDiscrete_eval_ne_zero (μ := μ) hX hm
  have hn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.le hr₁)
  have he : ENNReal.ofReal (-Real.log r) * μ Outside ≤
      ∫⁻ ω, ENNReal.ofReal (-Real.log ((ν ω).real {X ω})) ∂μ := by
    rw [← setLIntegral_const, ← lintegral_indicator hout]
    refine lintegral_mono_ae ?_
    filter_upwards [hprob, hmass] with ω hω hω'
    by_cases ho : ω ∈ Outside
    · rw [indicator_of_mem ho]
      have : IsProbabilityMeasure (ν ω) := hω
      have htop : ν ω {X ω} ≠ ⊤ := measure_ne_top _ _
      have hnot : X ω ∉ K ω := ho
      have ht : ν ω {X ω} ≤ ENNReal.ofReal r := by
        by_contra! hh
        exact hnot ((hKm ω (X ω)).2 ⟨measure_univ, hh⟩)
      have hrp : 0 < (ν ω).real {X ω} := ENNReal.toReal_pos hω' htop
      have hpr : (ν ω).real {X ω} ≤ r := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
        rw [ENNReal.toReal_ofReal hr.le] at h
        exact h
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hrp hpr))
    · rw [indicator_of_notMem ho]
      exact zero_le
  refine ⟨K, hmeas, hcard, ?_⟩
  have h := condMutualInfoEntropySplit Ω (mΩ := mΩ) μ α X hX
  have hs := h.2 m ⊥ hm bot_le
  rw [h.1, sup_bot_eq] at hs
  change discreteEntropy μ X = condMutualInfo μ X m ⊥ +
    ∫⁻ ω, (∑' a : α, ENNReal.ofReal (Real.negMulLog ((condLawDiscrete μ m X ω).real {a}))) ∂μ at hs
  rw [entropy_integral_observed (μ := μ) hX hm] at hs
  rw [hs]
  exact add_le_add le_rfl he

end KPZ.LongFlat

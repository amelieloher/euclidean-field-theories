module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Defs.Sec09a.Information
import KPZ.Proofs.Sec09a.LongFlat.EntropyThreshold
import Mathlib.Tactic.Linarith

/-!
# Threshold lists on the noise coordinate

The conversion from a threshold list for a conditional law on the joint space to a list
determined by the regional noise, used in Step 4 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

private theorem factorFinsetThroughFst {Ω β α : Type*} [Countable α]
    (m : MeasurableSpace Ω) (K : Ω × β → Finset α)
    (hK : Measurable[m.comap Prod.fst] K) (y : β) :
    ∃ L : Ω → Finset α, Measurable[m] L ∧ ∀ p : Ω × β, L p.1 = K p := by
  let L (ω : Ω) := K (ω, y)
  have he : Measurable[m, m.comap Prod.fst] (fun ω : Ω => (ω, y)) := by
    exact measurable_comap_iff.2 (@measurable_id Ω m)
  refine ⟨L, hK.comp he, ?_⟩
  intro p
  have hp := hK (measurableSet_singleton (K p))
  obtain ⟨S, _, hS⟩ := MeasurableSpace.measurableSet_comap.1 hp
  have hm : p.1 ∈ S := by
    have hh : p ∈ K ⁻¹' {K p} := rfl
    rwa [← hS] at hh
  have hm' : (p.1, y) ∈ K ⁻¹' {K p} := by
    rw [← hS]
    exact hm
  exact hm'

/-- The expected information and the cost of the unlisted positions fit under the entropy cap. -/
theorem forecastThresholdEntropy {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (S : Set (ℝ × Plane))
    (Q : Measure (Ω × Path)) [IsProbabilityMeasure Q] (P : Measure Ω)
    (hm : noiseSigma ξ S ≤ mΩ)
    (X : Ω × Path → Fin 2 → ℤ) (hX : Measurable X) {p E : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (hE : 0 ≤ E)
    (hEnt : discreteEntropy Q X ≤ ENNReal.ofReal E) :
    ∃ K : Ω → Finset (Fin 2 → ℤ), IsRandomFinsetIn P (noiseSigma ξ S) K ∧
      (∀ ω, ((K ω).card : ℝ) ≤ 1 / p) ∧
      condMutualInfo Q X (pathNoiseSigma ξ S) ⊥ ≠ ⊤ ∧
      (condMutualInfo Q X (pathNoiseSigma ξ S) ⊥).toReal +
        (-Real.log p) * (1 - Q.real {z | X z ∈ K z.1}) ≤ E := by
  have hσ : pathNoiseSigma ξ S ≤ (inferInstance : MeasurableSpace (Ω × Path)) :=
    (MeasurableSpace.comap_mono (g := Prod.fst) hm).trans measurable_fst.comap_le
  obtain ⟨L, hL, hLcard, hI⟩ := conditionalThresholdList (μ := Q) hX hσ hp hp₁
  obtain ⟨K, hK, hLK⟩ := factorFinsetThroughFst (noiseSigma ξ S) L hL (0 : Path)
  let A : Set (Ω × Path) := {z | X z ∈ K z.1}
  have hAm : MeasurableSet A := by
    have hK' : Measurable (fun z : Ω × Path => K z.1) :=
      (hK.mono hm le_rfl).comp measurable_fst
    have hAeq : A = ⋃ a : Fin 2 → ℤ, X ⁻¹' {a} ∩ {z | a ∈ K z.1} := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.2 ⟨X z, ⟨rfl, hz⟩⟩
      · intro hz
        obtain ⟨a, ha, hmem⟩ := mem_iUnion.1 hz
        have ha' : X z = a := ha
        change X z ∈ K z.1
        rwa [ha']
    rw [hAeq]
    exact MeasurableSet.iUnion fun a =>
      (hX (measurableSet_singleton a)).inter
        (measurableSet_setOfPred.2 ((measurable_finset_mem a).comp hK'))
  have hAc : {z | X z ∉ L z} = Aᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, A, hLK z]
  rw [hAc] at hI
  let I := condMutualInfo Q X (pathNoiseSigma ξ S) ⊥
  have hW : I + ENNReal.ofReal (-Real.log p) * Q Aᶜ ≤ ENNReal.ofReal E := hI.trans hEnt
  have hI0 : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hW)
  have hW' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
  rw [ENNReal.toReal_add hI0 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hp.le hp₁)),
    ENNReal.toReal_ofReal hE] at hW'
  change I.toReal + (-Real.log p) * Q.real Aᶜ ≤ E at hW'
  rw [probReal_compl_eq_one_sub hAm] at hW'
  refine ⟨K, ?_, ?_, hI0, hW'⟩
  · intro F
    exact ⟨{ω | K ω = F}, hK (measurableSet_singleton F), Filter.EventuallyEq.rfl⟩
  · intro ω
    rw [hLK (ω, 0)]
    exact hLcard _

end KPZ.LongFlat

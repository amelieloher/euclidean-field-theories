module

public import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
public import KPZ.Statements.Sec05.Comparison
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Sec06.OneStep.Adjoint
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Ordinary variation of the lifted coefficients, tested without
requiring periodicity (Step 4 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

/-- A signed measure's variation norm is bounded by a bound that holds for
all measurable unit tests on the lifted space. -/
public theorem ordinaryVariation_le_of_tests {n : ℕ} (ν : PositionMeasures n) (C : ℝ≥0∞)
    (h : ∀ f : (Fin n → Plane) → ℝ, Measurable f → (∀ X, |f X| ≤ 1) →
      ENNReal.ofReal |integrateSigned ν f| ≤ C) :
    weightedVariation 1 ν ≤ C := by
  classical
  obtain ⟨S,hS,hpos,hneg,hp,hn⟩ := ν.toJordanDecomposition_spec
  let f : (Fin n → Plane) → ℝ :=
    S.indicator (fun _ => 1) - Sᶜ.indicator (fun _ => 1)
  have hf : Measurable f := (measurable_one.indicator hS).sub (measurable_one.indicator hS.compl)
  have hB (X : Fin n → Plane) : |f X| ≤ 1 := by by_cases h : X ∈ S <;> simp [f,h]
  have hP : ν.toJordanDecomposition.posPart univ = ENNReal.ofReal (ν S) := by
    have hh := SignedMeasure.toMeasureOfZeroLE_real_apply ν hpos hS MeasurableSet.univ
    rw [← hp,inter_univ,measureReal_def] at hh
    rw [← hh,ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  have hN : ν.toJordanDecomposition.negPart univ = ENNReal.ofReal (-ν Sᶜ) := by
    have hh := SignedMeasure.toMeasureOfLEZero_real_apply ν hneg hS.compl MeasurableSet.univ
    rw [← hn,inter_univ,measureReal_def] at hh
    rw [← hh,ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
  have hpos' : 0 ≤ ν S := ν.nonneg_of_zero_le_restrict hpos
  have hneg' : 0 ≤ -ν Sᶜ := neg_nonneg.mpr (ν.nonpos_of_restrict_le_zero hneg)
  let _ : IsFiniteMeasure ν.variation := SignedMeasure.totalVariation_eq_variation ν ▸ inferInstance
  have hi {U : Set (Fin n → Plane)} (hU : MeasurableSet U) :
      ν.Integrable (U.indicator (fun _ => (1:ℝ))) :=
    OneStep.signedIntegrable_bdd ν (measurable_one.indicator hU) (B := 1)
      (fun X => by by_cases h : X ∈ U <;> simp [h])
  have he : integrateSigned ν f = ν S - ν Sᶜ := by
    unfold integrateSigned f
    rw [VectorMeasure.integral_sub (hi hS) (hi hS.compl),
      VectorMeasure.integral_indicator_const 1 hS,VectorMeasure.integral_indicator_const 1 hS.compl]
    change 1 * ν S - 1 * ν Sᶜ = _
    rw [one_mul,one_mul]
  have hh := h f hf hB
  rw [he,abs_of_nonneg (sub_nonneg.mpr ((neg_nonneg.mp hneg').trans hpos'))] at hh
  rw [ordinaryVariation_mass,show ν.totalVariation = ν.toJordanDecomposition.posPart +
      ν.toJordanDecomposition.negPart from rfl, Measure.add_apply,hP,hN,
    ← ENNReal.ofReal_add hpos' hneg',← sub_eq_add_neg]
  exact hh

public theorem ordinaryVariation_map_le {m n : ℕ} (ν : PositionMeasures m)
    {p : (Fin m → Plane) → Fin n → Plane} (hp : Measurable p) :
    weightedVariation 1 (ν.map p) ≤ weightedVariation 1 ν := by
  rw [ordinaryVariation_mass,ordinaryVariation_mass,SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation_eq_variation]
  exact (VectorMeasure.variation_map_le (μ := ν) (φ := p) univ).trans_eq
    (by rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ])

public theorem ordinaryVariation_triangle {n : ℕ} (P Q R : PositionMeasures n) :
    weightedVariation 1 (P-R) ≤ weightedVariation 1 (P-Q) + weightedVariation 1 (Q-R) := by
  rw [show P-R = (P-Q)+(Q-R) by abel]
  exact weightedVariation_add 1 _ _

public theorem ordinaryVariation_comm {n : ℕ} (P Q : PositionMeasures n) :
    weightedVariation 1 (P-Q) = weightedVariation 1 (Q-P) := by
  rw [← neg_sub, ← neg_one_smul ℝ (Q-P),weightedVariation_smul]
  simp only [abs_neg,abs_one,ENNReal.ofReal_one,one_mul]

/-- Every lifted unit test gives a periodic unit test after projection,
with the same value against a projected measure. -/
public theorem projected_unitTest {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f) (hB : ∀ X, |f X| ≤ 1) :
    f ∘ projectPositions l ∈ unitTests l n ∧
      ∀ ν : PositionMeasures n, IsProjectedMeasure l ν →
        integrateSigned ν (f ∘ projectPositions l) = integrateSigned ν f := by
  obtain ⟨hm,_,hp,_⟩ := projectedPositionVariation.1 l hl hlt n
  refine ⟨⟨hf.comp hm,fun β hβ X => congrArg f (hp β hβ X),fun X => hB _⟩,?_⟩
  intro ν hν
  have hh := OneStep.signedIntegral_map_bdd ν hm hf hB
  rw [hν] at hh
  exact hh.symm

end KPZ.Expansion

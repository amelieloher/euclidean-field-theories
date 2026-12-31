module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Comparison

/-!
# Changing the time and the test in a path functional

Separate the change of weights from the deterministic change of test and
use the uniform moment estimates for each.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

public theorem test_changing_moments (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {T : ℝ} (hT : 0 ≤ T)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T)
    {G H : I → (Fin n → Path) → ℝ} (hG : ∀ i, Measurable (G i)) (hH : ∀ i, Measurable (H i))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hb : ∀ i X, ‖G i X‖ ≤ B ∧ ‖H i X‖ ≤ B)
    (hdiff : ∀ i X, ‖G i X - H i X‖ ≤ C * Real.sqrt (t i - s i)) :
    MomentBound P (fun i ω =>
      testAt η d v ξ (t i) Λ (G i) ω - testAt η d v ξ (s i) Λ (H i) ω)
        (fun i => ENNReal.ofReal (Real.sqrt (t i - s i))) := by
  let ρ (i : I) := ENNReal.ofReal (Real.sqrt (t i - s i))
  have htest := (test_moment_family (η := η) hξ hd hv hdl Λ hT
    (s := t) (t := t) (fun i => (hs i).trans (hst i)) (fun _ => le_rfl) ht
    (fun i => (hG i).sub (hH i)) (fun _ => mul_nonneg hC (Real.sqrt_nonneg _)) hdiff).1
  have h₁ : MomentBound P (fun i => testAt η d v ξ (t i) Λ (fun X => G i X - H i X)) ρ :=
    htest.scale_rate (D := C.toNNReal) fun i => by
      rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hC]
  have hweights := (test_moment_family (η := η) hξ hd hv hdl Λ hT hs hst ht hH
    (D := fun _ => B) (fun _ => hB) (fun i X => (hb i X).2)).2
  have h₂ : MomentBound P (fun i ω => testAt η d v ξ (t i) Λ (H i) ω -
      testAt η d v ξ (s i) Λ (H i) ω) ρ :=
    hweights.scale_rate (D := B.toNNReal) fun i => by
      rw [ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul hB]
  refine (h₁.add h₂).congr fun i => ?_
  filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ ((hs i).trans (hst i))).prod_left_ae]
    with ω hω
  rw [test_sub hω (hG i) (hH i) (fun X => (hb i X).1) (fun X => (hb i X).2)]
  ring

end KPZ.Foundations.InterpolationMain

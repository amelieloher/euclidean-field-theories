module

public import KPZ.Proofs.Sec06.Futures.Operators
public import KPZ.Proofs.Sec06.Futures.ProductLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Basic

/-! Marginalisation of the unused input draws when a pair of trial terms
is placed at a higher Taylor degree (the proof of Lemma 6.7). -/

open MeasureTheory Set KPZ.Trial
open scoped ENNReal

namespace KPZ.Futures

private theorem futureProfileRow_marginal (η : Mollifier) (d : ℝ)
    (l : ℝ≥0∞) (D₁ D₂ : ℕ → ℝ) (T : ℝ) (n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ)
    (ha : q₁+q₂ ≤ a) (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ)
    (Z : Fin (n₀+n₁+n₂+2*a) → Plane) :
    futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f Z =
      futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl f
        (fun i => Z (Fin.castLE (by omega) i)) := rfl

public theorem integrate_futureProfileRow_marginal (η : Mollifier) (d : ℝ)
    (l : ℝ≥0∞) (D₁ D₂ : ℕ → ℝ) (T : ℝ) (n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ)
    (ha : q₁+q₂ ≤ a) (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ)
    (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hm : Measurable (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl f)) :
    (∫ Z, futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f Z
      ∂Measure.pi (fun _ : Fin (n₀+n₁+n₂+2*a) => μ)) =
    ∫ Z, futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl f Z
      ∂Measure.pi (fun _ : Fin (n₀+n₁+n₂+2*(q₁+q₂)) => μ) := by
  let e : Fin (n₀+n₁+n₂+2*(q₁+q₂)) ↪ Fin (n₀+n₁+n₂+2*a) := Fin.castLEEmb (by omega)
  let g (Z : Fin (n₀+n₁+n₂+2*a) → Plane) (i : Fin (n₀+n₁+n₂+2*(q₁+q₂))) := Z (e i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  have he := pi_injective_sample μ e
  rw [← he, integral_map hg.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (futureProfileRow_marginal η d l D₁ D₂ T
    n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f))

/-- The extra draws are unused for this row, in the averaged stationary law. -/
public theorem stationary_futureProfileRow_marginal (η : Mollifier) {d : ℝ} (hd : 0 < d)
    (hd₁ : d ≤ 1) {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    (D₁ D₂ : ℕ → ℝ) (hD₁ : ∀ j, D₁ j ∈ Ioc (0 : ℝ) 1) (hD₂ : ∀ j, D₂ j ∈ Ioc (0 : ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ q₁ q₂ r₁ r₂ a : ℕ) (ha : q₁+q₂ ≤ a)
    {μ : Measure Height} {v : ℝ} (hμ : IsStationaryLaw η d v l μ)
    (B : PositionMeasures (n₀+n₁+n₂+2*a)) (hB : IsStationarySampleLaw μ l (1+T) B)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h₁ : ∀ f ∈ unitTests l n₁, IsPeriodicTest l (profileTrialTest η d l 1 D₁ f q₁ T r₁) ∧
      ∀ Y, |profileTrialTest η d l 1 D₁ f q₁ T r₁ Y| ≤ C₁)
    (h₂ : ∀ f ∈ unitTests l n₂, IsPeriodicTest l (profileTrialTest η d l 1 D₂ f q₂ T r₂) ∧
      ∀ Y, |profileTrialTest η d l 1 D₂ f q₂ T r₂ Y| ≤ C₂)
    (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ) (hf : f ∈ unitTests l (n₀+n₁+n₂)) :
    integrateSigned B (futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f) =
      ∫ h, ∫ X, futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl f X
        ∂Measure.pi (fun _ => maximiser (1+T) h 0) ∂μ := by
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨hm,hp,hb⟩ := futureProfileRow_bound η hd hd₁ hl₀ hlt D₁ D₂ hD₁ hD₂ hT ha hC₂ h₁ h₂ f hf
  let R := futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f
  let C := C₁*C₂
  have hC : 0 < C := mul_pos hC₁ hC₂
  let g (X : Fin (n₀+n₁+n₂+2*a) → Plane) := R X / C
  have hg : g ∈ unitTests l (n₀+n₁+n₂+2*a) :=
    ⟨hm.div_const _, fun β hb X => congrArg (· / C) (hp β hb X), fun X => by
      change |R X / C| ≤ 1
      rw [abs_div, abs_of_pos hC, div_le_one₀ hC]
      exact hb X⟩
  have he : R = fun X => C * g X := funext fun X => by dsimp [g]; field_simp
  have hB' := hB.2 g hg.1 hg.2.1 hg.2.2
  have he' : integrateSigned B R = C * integrateSigned B g := by
    conv_lhs => rw [he]
    exact VectorMeasure.integral_fun_smul B (ContinuousLinearMap.mul ℝ ℝ) C g
  have hmean : (∫ h, ∫ X, R X ∂Measure.pi (fun _ => maximiser (1+T) h 0) ∂μ) =
      C * ∫ h, ∫ X, g X ∂Measure.pi (fun _ => maximiser (1+T) h 0) ∂μ := by
    conv_lhs => rw [he]
    simp_rw [integral_const_mul]
  change integrateSigned B R = _
  rw [he', hB', ← hmean]
  have hR := represented_futureProfileRow η hd hd₁ hl₀ hlt D₁ D₂ hD₁ hD₂ hT
    n₀ n₁ n₂ q₁ q₂ r₁ r₂ (q₁+q₂) le_rfl
  have hm' := represented_measurable hR hf.1 ⟨1,hf.2.2⟩
  obtain ⟨κ,hκ,hagree⟩ := Foundations.maximiserMeasurable.2.2.2
    (1+T) (by linarith) l hl₀ hlt 0
  apply integral_congr_ae
  filter_upwards [hμ.2.1] with h hh
  have hp : IsProbabilityMeasure (maximiser (1+T) h 0) := (hagree h hh.1) ▸ hκ.isProbabilityMeasure h
  exact integrate_futureProfileRow_marginal η d l D₁ D₂ T n₀ n₁ n₂ q₁ q₂ r₁ r₂ a ha f _ hm'

end KPZ.Futures

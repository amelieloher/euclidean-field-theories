module

public import SigmaModel.Statements.Bg.Sphere.DerivativeBounds

/-!
# b.rot-deriv-bounds

Further closure rules of the class `ModerateAmbient`. To keep an exact rate, use the rules with `b` replaced by one
in coordinates multiplied by `b`; the pointwise bound for rotation words then restores the power.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Bg

/-- Averages against an unnormalised weight with a moderate score (L2740–L2760). The score of the integral is the
average of the score, so the bound for the next level is a conclusion. -/
def ModerateRatio.Stmt : Prop :=
  ∀ {T O : Type*} {V W : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    [∀ t, FiniteDimensional ℝ (V t)] [∀ t, CompleteSpace (W t)]
    (Ω : T → Type*) [∀ t, MeasurableSpace (Ω t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)) (μ : ∀ t, Measure (Ω t)),
    (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (p : O → ∀ t, V t → Ω t → ℝ)
      (S : O → ∀ t, V t → Ω t → V t →L[ℝ] ℝ)
      (F : O → ∀ t, V t → Ω t → W t),
      (∀ o t v, v ∈ U t → (∀ z, 0 ≤ p o t v z) ∧ Integrable (p o t v) (μ t) ∧
        0 < (∫ z, p o t v z ∂μ t) ∧
        (∀ z, HasFDerivAt (fun y => p o t y z) (p o t v z • S o t v z) v) ∧
        StronglyMeasurable (F o t v) ∧ StronglyMeasurable (S o t v)) →
      ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
        (fun o a v => F o a.1 v a.2) →
      ModerateAmbient (fun a : Σ t, Ω t => b a.1) (fun a => U a.1)
        (fun o a v => S o a.1 v a.2) →
      ModerateAmbient b U
          (fun o t v => (∫ z, p o t v z ∂μ t)⁻¹ • ∫ z, p o t v z • F o t v z ∂μ t) ∧
        ModerateAmbient b U
          (fun o t v => fderiv ℝ (fun y => Real.log (∫ z, p o t y z ∂μ t)) v) ∧
        ∀ o t, ∀ v ∈ U t, fderiv ℝ (fun y => Real.log (∫ z, p o t y z ∂μ t)) v =
          (∫ z, p o t v z ∂μ t)⁻¹ • ∫ z, p o t v z • S o t v z ∂μ t

/-- The logarithm. First under bounds relative to the function itself, as for the selector mixture (L2743, L2754–L2758);
then under a polynomial lower bound. -/
def ModerateLog.Stmt : Prop :=
  ∀ {T O : Type*} {V : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)), (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (F : O → ∀ t, V t → ℝ),
      (∀ o t v, v ∈ U t → 0 < F o t v) → (∀ o t, ContDiffOn ℝ ∞ (F o t) (U t)) →
      ((∀ r : ℕ, ∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t,
          ‖iteratedFDerivWithin ℝ r (F o t) (U t) v‖ ≤ C * b t ^ e * F o t v) →
        ModerateAmbient b U (fun o t v => fderiv ℝ (fun y => Real.log (F o t y)) v)) ∧
      (∀ k : ℕ, ModerateAmbient b U F →
        (∀ o, ∃ C : ℝ, ∀ t, ∀ v ∈ U t, (F o t v)⁻¹ ≤ C * b t ^ k) →
        ModerateAmbient b U (fun o t v => Real.log (F o t v)))

/-- Closure under differentiation, and the way back from the derivative and the value (L3886–L3888, L4003–L4016). -/
def ModerateDerivative.Stmt : Prop :=
  ∀ {T O : Type*} {V W : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    (b : T → ℝ) (U : ∀ t, Set (V t)), (∀ t, 1 ≤ b t) → (∀ t, IsOpen (U t)) →
    ∀ (F : O → ∀ t, V t → W t),
      ModerateAmbient b U F ↔
        (∀ o t, DifferentiableOn ℝ (F o t) (U t)) ∧
        (∃ e : ℕ, ∀ o, ∃ C : ℝ, 0 < C ∧ ∀ t, ∀ v ∈ U t, ‖F o t v‖ ≤ C * b t ^ e) ∧
        ModerateAmbient b U (fun o t v => fderiv ℝ (F o t) v)

/-- Rotation words of length `r` from ambient derivatives, at one configuration and with the bound as a parameter.
This keeps the exact power `b ^ r` of L2742, used at L3282–L3284. -/
def RotWordAmbient.Stmt : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n : ℕ) (F : (ι → Amb n) → E) (q : Config ι n) (N : ℝ),
      ContDiffAt ℝ r F (ambientConfig q) →
      (∀ m, 1 ≤ m → m ≤ r → ‖iteratedFDeriv ℝ m F (ambientConfig q)‖ ≤ N) →
      ∀ w : List (ι × (Amb n →L[ℝ] Amb n)), w.length = r → (∀ c ∈ w, ‖c.2‖ ≤ 1) →
        ‖rotWord w F (ambientConfig q)‖ ≤ C * N

end SigmaModel.Bg

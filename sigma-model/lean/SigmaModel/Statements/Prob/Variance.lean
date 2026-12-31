module

public import Mathlib.Probability.CondVar
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# b.grad.totalVariance, b.gap-product-var, b.gap-schur, b.tilt.varianceexp
P2:L3592–3602, L5516–5521, L6117–6149.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

/-- Kernel form of total variance. P2:L3592–3596. Apply twice. -/
def ProbTotalVariance.Stmt : Prop :=
  ∀ (A X : Type*) [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A X) [IsMarkovKernel K]
    (f : A × X → ℝ), Measurable f → MemLp f 2 (μ ⊗ₘ K) →
    variance f (μ ⊗ₘ K) =
      variance (fun a => ∫ x, f (a, x) ∂K a) μ +
      ∫ a, variance (fun x => f (a, x)) (K a) ∂μ

/-- The sigma algebra of all coordinates other than i. -/
abbrev probOffSite {I : Type*} (X : I → Type*) [∀ i, MeasurableSpace (X i)] (i : I) :
    MeasurableSpace (∀ j, X j) :=
  MeasurableSpace.comap (fun x => fun j : {j : I // j ≠ i} => x j) inferInstance

/-- Efron–Stein on a finite dependent product of probability spaces. P2:L6143–6146. -/
def ProbProductVariance.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → ℝ), MemLp f 2 (Measure.pi μ) →
    variance f (Measure.pi μ) ≤
      ∑ i, ∫ x, condVar (probOffSite X i) f (Measure.pi μ) x ∂Measure.pi μ

/-- Density comparison for single-site residuals. P2:L6146–6149.
Both measures are probabilities and the density ratio is bounded above and below. -/
def ProbDensityVariance.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (X : I → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure (∀ i, X i)) [IsProbabilityMeasure ν]
    (p : (∀ i, X i) → ℝ≥0∞) (a b : ℝ),
    0 < a → a ≤ b → Measurable p → ν = (Measure.pi μ).withDensity p →
    (∀ x, ENNReal.ofReal a ≤ p x ∧ p x ≤ ENNReal.ofReal b) →
    ∀ f : (∀ i, X i) → ℝ, MemLp f 2 ν →
      variance f ν ≤ (b / a) * ∑ i, ∫ x, condVar (probOffSite X i) f ν x ∂ν

/-- Weighted Schur bound with the two separate fibre L¹ bounds of P2:L6119.
Here p is the joint density relative to the product of its marginals. -/
def ProbCovarianceSchur.Stmt : Prop :=
  ∀ (A B : Type*) [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (p : A × B → ℝ) (ε : ℝ), Measurable p → (∀ z, 0 ≤ p z) → 0 ≤ ε →
    (∀ a, Integrable (fun b => |p (a,b) - 1|) ν ∧
      (∫ b, |p (a,b) - 1| ∂ν) ≤ ε) →
    (∀ b, Integrable (fun a => |p (a,b) - 1|) μ ∧
      (∫ a, |p (a,b) - 1| ∂μ) ≤ ε) →
    ∀ (u : A → ℝ) (v : B → ℝ), Measurable u → Measurable v →
      MemLp u 2 μ → MemLp v 2 ν →
      Integrable (fun z : A × B => u z.1 * v z.2 * (p z - 1)) (μ.prod ν) ∧
      |∫ z, u z.1 * v z.2 * (p z - 1) ∂μ.prod ν| ≤
        ε * Real.sqrt (∫ a, (u a)^2 ∂μ) * Real.sqrt (∫ b, (v b)^2 ∂ν)

/-- Variance factorization from the correlation bound of the two conditional
sigma algebras. P2:L6127–6135. The means are conditional expectations. -/
def ProbTwoBlockVariance.Stmt : Prop :=
  ∀ (X : Type*) [m : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : MeasurableSpace X) (ε : ℝ), a ≤ m → b ≤ m → 0 ≤ ε →
    (∀ u v : X → ℝ, StronglyMeasurable[a] u → StronglyMeasurable[b] v →
      MemLp u 2 μ → MemLp v 2 μ → (∫ x, u x ∂μ) = 0 → (∫ x, v x ∂μ) = 0 →
      |∫ x, u x * v x ∂μ| ≤
        ε * Real.sqrt (∫ x, (u x)^2 ∂μ) * Real.sqrt (∫ x, (v x)^2 ∂μ)) →
    ∀ f : X → ℝ, MemLp f 2 μ →
      (1 - ε) * variance f μ ≤ ∫ x, (condVar a f μ x + condVar b f μ x) ∂μ

/-- Taylor expansion about the mean for bounded F, uniformly in the law.
P2:L5516–5519. The constant is fixed before the probability space. -/
def ProbVarianceExp.Stmt : Prop :=
  ∀ (p M : ℝ), 0 < p → 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type*) [MeasurableSpace X]
      (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ),
      Measurable F → (∀ x, |F x| ≤ M) →
      p⁻¹ * Real.log (∫ x, Real.exp (p * F x) ∂μ) ≤
        (∫ x, F x ∂μ) + C * variance F μ

end SigmaModel

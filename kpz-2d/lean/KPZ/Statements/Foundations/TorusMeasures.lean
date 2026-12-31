module

public import KPZ.Defs.TrialOperators
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Order.Filter.ENNReal

/-! Projected position measures and the kernels of the expansion recursion. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace KPZ.Foundations

/-- The representative and weighted test duality used in Definition 6.2, the proof of Lemma 6.5,
Step 1 of the proof of Lemma 6.6 and Step 2 of the proof of Theorem 6.4.
Every bounded measurable test extends periodically by composition with `projectPositions`.
The weight is periodic and bounded on the torus, as for the schedule weights. The norm of the
projection tends to the planar norm by restricting to expanding cubes. -/
def ProjectedPositionVariation.Stmt : Prop :=
  (∀ (l : ℝ≥0∞), 1 ≤ l → l < ⊤ → ∀ n : ℕ,
    let π : (Fin n → Plane) → (Fin n → Plane) := projectPositions l
    Measurable π ∧ (∀ X, π (π X) = π X) ∧ IsPeriodicTest l π ∧
    (∀ X i, X i - π X i ∈ lattice l) ∧
    (∀ ν : PositionMeasures n, SignedMeasure.totalVariation (ν.map π) ≤ ν.totalVariation.map π) ∧
    ∀ (ν : PositionMeasures n), IsProjectedMeasure l ν →
      ∀ W : (Fin n → Plane) → ℝ, Measurable W → IsPeriodicTest l W →
        (∀ X, 0 ≤ W X) → (∃ M : ℝ, ∀ X, W X ≤ M) →
        weightedVariation W ν = ⨆ f : (Fin n → Plane) → ℝ,
          ⨆ (_ : Measurable f), ⨆ (_ : IsPeriodicTest l f), ⨆ (_ : ∀ X, |f X| ≤ W X),
            ENNReal.ofReal |integrateSigned ν f|) ∧
  ∀ (n : ℕ) (ν : PositionMeasures n),
    Tendsto (fun L : ℝ => weightedVariation 1 (ν.map (projectPositions (ENNReal.ofReal L))))
      atTop (𝓝 (weightedVariation 1 ν))

/-- Integration of a bounded joint test against a setwise measurable finite signed family,
as used in the proofs of Theorem 6.4 and Lemmas 6.10 and 6.12. Weak limits in variation preserve
the setwise measurability by pointwise convergence. -/
def MeasurablePositionMeasureIntegral.Stmt : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (n : ℕ) (ν : A → PositionMeasures n),
    (∀ S : Set (Fin n → Plane), MeasurableSet S → Measurable fun a => ν a S) →
    ∀ f : A × (Fin n → Plane) → ℝ, Measurable f → (∃ M : ℝ, ∀ z, |f z| ≤ M) →
      Measurable fun a => integrateSigned (ν a) (fun X => f (a, X))

/-- Integration of a weighted position kernel against a finite signed input, used for
conditional sample averages, free transfers, insertions and time-integrated trial measures
(Definition 6.3 and the proofs of Theorem 6.4 and Lemmas 6.5, 6.6 and 6.7). The row integrability
bound allows the unbounded height powers in the sample averages. -/
def WeightedPositionKernelIntegral.Stmt : Prop :=
  ∀ (A : Type) [MeasurableSpace A] (n : ℕ) (ν : SignedMeasure A)
    (κ : Kernel A (Fin n → Plane)) [IsMarkovKernel κ]
    (w : A × (Fin n → Plane) → ℝ), Measurable w →
    (∀ a, Integrable (fun X => w (a, X)) (κ a)) →
    Integrable (fun a => ∫ X, |w (a, X)| ∂κ a) ν.totalVariation →
    ∃ σ : PositionMeasures n,
      (∀ f : (Fin n → Plane) → ℝ, Measurable f → (∃ M : ℝ, ∀ X, |f X| ≤ M) →
        Integrable (fun a => ∫ X, w (a, X) * f X ∂κ a) ν.totalVariation ∧
        integrateSigned σ f = integrateSigned ν (fun a => ∫ X, w (a, X) * f X ∂κ a)) ∧
      ∀ W : (Fin n → Plane) → ℝ≥0∞, Measurable W →
        ∫⁻ X, W X ∂σ.totalVariation ≤
          ∫⁻ a, ∫⁻ X, ENNReal.ofReal |w (a, X)| * W X ∂κ a ∂ν.totalVariation

/-- The free backwards transitions of Section 6.3, used in the proofs of Theorem 6.4 and
Lemmas 6.5 and 6.7. For the plane, `bridge` is the Brownian bridge from zero to the specified
endpoint in each coordinate. On a finite torus, the rows are mixtures over the Gaussian-weighted
lifts of the endpoints. The test identities include the equal-time identity. -/
def FreePositionTransfer.Stmt : Prop :=
  ∀ (l : ℝ≥0∞), 1 ≤ l → ∀ (n : ℕ) (r s t : ℝ), 0 < r → r ≤ s → s ≤ t →
    ∀ f : (Fin n → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
      (∀ X, |f X| ≤ 1) →
      let π : (Fin n → Plane) → (Fin n → Plane) := projectPositions l
      let freeLaw := fun b => (Measure.pi (fun _ : Fin n =>
        volume.withDensity fun x : Plane => ENNReal.ofReal (heatKernel b x))).map π
      (∀ Z, |freeTransfer l r t f Z| ≤ 1) ∧
      Measurable (freeTransfer l r t f) ∧ IsPeriodicTest l (freeTransfer l r t f) ∧
      (∀ Z, freeTransfer l s t (freeTransfer l r s f) Z = freeTransfer l r t f Z) ∧
      (∫ Z, freeTransfer l r t f Z ∂freeLaw t) = ∫ X, f X ∂freeLaw r ∧
      (l = ⊤ → ∀ Z : Fin n → Plane, freeTransfer l r t f Z =
        ∫ B, f (fun i => B i r) ∂Measure.pi (fun i => bridge 0 t 0 (Z i))) ∧
      (l < ⊤ → ∀ Z : Fin n → Plane,
        let term := fun β : Fin n → lattice l =>
          let Y := fun i => Z i + (β i : Plane)
          (∏ i, heatKernel t (Y i) / periodize l (heatKernel t) (Z i)) * freeTransfer ⊤ r t f Y
        Summable term ∧ freeTransfer l r t f Z = ∑' β, term β)

/-- The averaged stationary sample law of Section 6.3, used in the proof of Lemma 6.6.
Every coordinate injection gives the smaller sample law at the same smoothing time. -/
def StationarySampleMarginals.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → d ≤ 1 → 0 < v → 1 ≤ l → l < ⊤ →
    ∀ μ : Measure Height, IsStationaryLaw η d v l μ → ∀ s : ℝ, 0 < s →
    ∃ A : (n : ℕ) → PositionMeasures n,
      (∀ n, IsStationarySampleLaw μ l s (A n) ∧ IsSymmetricPositions (A n) ∧
        A n Set.univ = 1 ∧ ∀ S : Set (Fin n → Plane), 0 ≤ A n S) ∧
      ∀ (m n : ℕ) (e : Fin m ↪ Fin n), (A n).map (fun X => X ∘ e) = A m

end KPZ.Foundations

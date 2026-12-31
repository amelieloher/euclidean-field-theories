module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import SigmaModel.Statements.Bg.Gauss2.Basic

/-!
# b.cumulants

`p.mass.comparison` uses complex directions and repeated mixed derivatives at L6514–6519
and L6542–6547, then a partition expansion with a mixed block at L6549–6555.
The finite family consists of bounded measurable functions of spins, or their complex
linear combinations, and the zero-field law is a probability.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ContDiff NNReal

namespace SigmaModel.Bg

noncomputable section

/-- Mixed derivatives at zero, including repeated directions. B bounds the random variables
uniformly. The radius depends only on B and the number of directions. The reference for the
real formula is the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Laplace.lean`,
`logLaplaceCumulant`. -/
def JointCumulantDerivative.Stmt : Prop :=
  ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
    ∃ r : ℝ, 0 < r ∧
      ∀ {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (X : J → Ω → ℂ),
        Fintype.card J = k → (∀ j, Measurable (X j)) → (∀ j x, ‖X j x‖ ≤ B) →
        let e := fun (t : J → ℂ) x => Complex.exp (∑ j, t j * X j x)
        let M := fun t => ∫ x, e t x ∂μ
        (∀ t, Integrable (e t) μ) ∧
        (∀ t, ‖t‖ < r → ‖M t - 1‖ < 1) ∧
        ContDiffOn ℂ ∞ (fun t => Complex.log (M t)) (Metric.ball 0 r) ∧
        ∀ (m : ℕ) (a : Fin m → J), 0 < m →
          iteratedFDeriv ℂ m (fun t => Complex.log (M t)) 0
            (fun i => Pi.single (a i) 1) = jointCumulant μ (fun i => X (a i))

/-- Partition expansion for cumulants of products, in particular two groups. For two
groups the filter keeps partitions having a mixed block. Measurability and all finite
moments come from the bounded spin factors at L6514–6517 and L6554.
Real reference: the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/LeonovShiryaev.lean`,
`leonovShiryaev`. -/
def LeonovShiryaev.Stmt : Prop :=
  open Classical in
  ∀ {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m k : ℕ)
    (X : Fin m → Ω → 𝕜) (group : Fin m → Fin k),
    0 < k → (∀ i, ∀ p : ℝ≥0, MemLp (X i) p μ) →
    let F := fun j x => ∏ i ∈ univ.filter (fun i => group i = j), X i x
    (∀ s : Finset (Fin m), Integrable (fun x => ∏ i ∈ s, X i x) μ) ∧
    (∀ s : Finset (Fin k), Integrable (fun x => ∏ j ∈ s, F j x) μ) ∧
    jointCumulant μ F =
      ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin m)))).filter
        (ConnectsGroups group),
        ∏ b ∈ π.parts, jointCumulant μ (fun i : b => X i)

/-- Expansion in the coefficients of independent directional combinations, as in L6547.
All source factors are bounded spin coordinates at L6514–6517. Real reference:
the formalization of the four-dimensional model, `lean/Phi44/Proofs/Foundations/Fnd/Cumul/Basic.lean:jointCumulantMultilinear`.
-/
def JointCumulantLinearCombination.Stmt : Prop :=
  ∀ {Ω J K 𝕜 : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype K] [RCLike 𝕜] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : J → K → Ω → 𝕜) (a : J → K → 𝕜),
    Nonempty J → (∀ j k, ∀ p : ℝ≥0, MemLp (X j k) p μ) →
    jointCumulant μ (fun j x => ∑ k, a j k * X j k x) =
      ∑ r : J → K, (∏ j, a j (r j)) * jointCumulant μ (fun j => X j (r j))

end

/-- The cumulant of two variables is the covariance (L6549). -/
def JointCumulantTwo.Stmt : Prop :=
  ∀ {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] (μ : Measure Ω) (F : Fin 2 → Ω → 𝕜),
    jointCumulant μ F = (∫ x, F 0 x * F 1 x ∂μ) - (∫ x, F 0 x ∂μ) * ∫ x, F 1 x ∂μ

/-- For two groups the connected partitions are those with a mixed block (L2050, L6549). -/
def ConnectsTwoGroups.Stmt : Prop :=
  ∀ {ι : Type*} [DecidableEq ι] {s : Finset ι} (group : ι → Fin 2) (π : Finpartition s),
    ConnectsGroups group π ↔ ∃ b ∈ π.parts, ∃ i ∈ b, ∃ j ∈ b, group i ≠ group j

end SigmaModel.Bg

module

public import Mathlib.Probability.Independence.Integration

/-!
# b.independence

p.exp.product/local (L1483–1485, L1501–1505) supplies disjoint sets of fixed spins and
auxiliary draws after the support tests. Gaussian blocks with zero cross covariance
can use Mathlib's `HasGaussianLaw.iIndepFun_of_covariance_eval` followed by
`iIndepFun.integral_prod_eq_prod_integral`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

/-- Factor expectations of functions of disjoint coordinate sets for a product of
probability measures. The caller obtains measurability from local factors and
integrability from bounded factors, or the Gaussian domination at L1514.
Reference: balaban-lean (Apache-2.0, `LICENSE`),
`Balaban/Polymer/Mayer.lean:integral_prod_depOn` proves the bounded complex case. -/
def DisjointProductIntegral.Stmt : Prop :=
  ∀ {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] (X : ι → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset κ) (S : κ → Finset ι) (F : κ → ((i : ι) → X i) → 𝕜),
    (s : Set κ).PairwiseDisjoint S →
    (∀ k ∈ s, DependsOn (F k) (S k : Set ι)) →
    (∀ k ∈ s, Measurable (F k) ∧ Integrable (F k) (Measure.pi μ)) →
    Integrable (fun x => ∏ k ∈ s, F k x) (Measure.pi μ) ∧
      (∫ x, ∏ k ∈ s, F k x ∂Measure.pi μ) = ∏ k ∈ s, ∫ x, F k x ∂Measure.pi μ

end SigmaModel.Bg

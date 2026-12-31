module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# b.measurable-tests

Users b.fibred-l2, e.point.dual, e.scr.fix, e.scr.hole, u.s1213.measurable and
u.s1415.separate at L4753, L5816–L5825, L5862–L5877, L5918–L5933 and L7503–L7512.
Source for the dense-set argument: survey s1213, Measurable.lean, measurable_iSup_tests.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped InnerProductSpace

namespace SigmaModel.Bg

/-- The integrated variational score with measurable sources and a continuous
term in the test graph. On a fibre without integrable sources use the zero score. -/
noncomputable def kernelTestScore {Ω X 𝕜 E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (κ : Kernel Ω X) (U : Ω × X → E) (V : Ω × X → F)
    (j : C(X × E × F, ℝ)) (η : Ω) (a : C(X, E) × C(X, F)) : ℝ := by
  classical
  exact if Integrable (fun x => U (η, x)) (κ η) ∧
      Integrable (fun x => V (η, x)) (κ η) then
    ∫ x, RCLike.re ⟪U (η, x), a.1 x⟫_𝕜 + RCLike.re ⟪V (η, x), a.2 x⟫_𝕜 +
      j (x, a.1 x, a.2 x) ∂κ η
  else 0

/-- Supply the two regularity premises of `MeasurableTests.Stmt` for
kernel-integrated quadratic tests, including the L² source in L7503–L7508.
Put the negative graph norm density in `j`; the norms and inner products use
full contraction. A global L² source admits a strongly measurable representative
and has integrable sections almost everywhere by disintegration. The finite fibre
mass permits the unnormalized weight of L5729. -/
def KernelTestScores.Stmt : Prop :=
  ∀ (Ω X 𝕜 E F : Type*) [MeasurableSpace Ω]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [SecondCountableTopology F]
    (κ : Kernel Ω X) [IsSFiniteKernel κ] (U : Ω × X → E) (V : Ω × X → F)
    (j : C(X × E × F, ℝ)),
    (∀ η, IsFiniteMeasure (κ η)) → StronglyMeasurable U → StronglyMeasurable V →
    (∀ a, Measurable fun η => kernelTestScore (𝕜 := 𝕜) κ U V j η a) ∧
      (∀ η, Continuous fun a => kernelTestScore (𝕜 := 𝕜) κ U V j η a)

/-- One countable family suffices for every exterior parameter. Use the topology of
uniform convergence on the test and its differentiated components (L4753, L7508).
The scores for fixed tests are measurable by kernel integration. For L² fields use
measurable representatives and set scores to zero on the measurable exceptional set
of fibres where the field fails the required integrability. Continuity in the test
follows from the pairing bound there and is automatic on the exceptional set.
A positively weighted graph norm can be handled by taking the supremum of the
quadratic variational objective, or by normalizing the nonzero tests. -/
def MeasurableTests.Stmt : Prop :=
  ∀ (Ω T : Type*) [MeasurableSpace Ω] [TopologicalSpace T] [SecondCountableTopology T]
    (W : Set T) (score : Ω → T → ℝ),
    (∀ a ∈ W, Measurable fun η => score η a) →
    (∀ η, ContinuousOn (score η) W) →
    ∃ D : Set T, D ⊆ W ∧ D.Countable ∧
      (∀ η, (⨆ a ∈ W, (score η a : EReal)) = ⨆ a ∈ D, (score η a : EReal)) ∧
      Measurable (fun η => ⨆ a ∈ W, (score η a : EReal))

/- Near-maximizers for b.fibred-l2 (L4753) use Mathlib's `measurable_find` and
`Nat.find_spec` on an enumeration of the countable family. -/

/-- A measurable near-maximiser from a countable family (L4753). The level `N` serves the fibres with infinite
supremum. -/
def NearMaximizer.Stmt : Prop :=
  ∀ (Ω T : Type*) [MeasurableSpace Ω] [TopologicalSpace T] [SecondCountableTopology T]
    (W : Set T) (score : Ω → T → ℝ), W.Nonempty →
    (∀ a ∈ W, Measurable fun η => score η a) →
    (∀ η, ContinuousOn (score η) W) →
    ∃ a : ℕ → T, (∀ k, a k ∈ W) ∧ ∀ ε N : ℝ, 0 < ε → ∃ σ : Ω → ℕ, Measurable σ ∧
      ∀ η, min (⨆ b ∈ W, (score η b : EReal)) (N : EReal) ≤ ((score η (a (σ η)) + ε : ℝ) : EReal)

end SigmaModel.Bg

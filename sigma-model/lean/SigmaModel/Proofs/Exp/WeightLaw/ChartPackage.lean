module

public import SigmaModel.Proofs.Exp.WeightLaw.TestPackage
public import SigmaModel.Proofs.Exp.WeightLaw.TestReadout
public import SigmaModel.Proofs.Exp.WeightLaw.ReadGeometry

/-! Chart bounds for the common physical test, including value-only marked outputs (L7080–7092). -/

public section

namespace SigmaModel.WeightLaw

open IntegralBase DensityTransferBound GaussianCoordinates Classical Filter Bg
open scoped Topology
local notation "PointJet" => LiftFlatScore.JetAt

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

theorem free_fixed_union (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) :
    X.free B m ∪ X.fixed B m = X.sites B := by
  classical
  ext x
  simp [StepOn.free,StepOn.fixed]
  tauto

/-- All of the common chart hypotheses are supplied by the test package when the finite
free set is chosen as the read set. The zero-parameter test needs only the value bound. -/
theorem chart_package (X : StepOn 𝕜 n G G') (C : Finset (StepLabel G G')) (M : ℝ)
    (hTest : TestPackage X C M) (hu : 0 < X.u') (B : Finset G')
    (hB : X.selections.support C = B) (I : Finset G)
    (hi : X.free B (StepOn.patternOf C) = I)
    (V : Config G' n) (hGood : X.GoodOutput C V) {j : ℕ} (A : Fin j → G' → Skew n)
    (hrot : ∀ᶠ z in nhds (0 : Fin j → ℝ), X.GoodOutput C (rotateSpins A z V))
    (hno : (∀ l ∈ C, l.outs = ∅) ∨ j = 0) :
    let m := StepOn.patternOf C
    let I₀ := physicalSites X B C
    let _hI : I ⊆ X.free B m := hi.symm ▸ Finset.Subset.rfl
    ∀ (choice : G' → Option Lattice) (_hchoice : ∀ y k, choice y = some k → k ∈ X.g.block)
      (η : Config (X.fixed B m) n),
      let Ψ := fun W => X.integrand B C W choice
      let T := stepPoles X I V
      let S := heldSites I₀ I
      let R := stepFrames X I A
      let f := fun v y => stepTest X B m η I V A Ψ y (heldRead T S (R y) v)
      (∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ z in nhds (0 : Fin j → ℝ), ∀ v, PointJet 8 (f v) z D) ∧
      (j ≤ 8 → (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * ‖v‖) → ∀ v, jetNorm 8 (f v) 0 ≤ Real.exp 1*M) := by
  subst B
  intro m I₀ hI choice hchoice η Ψ T S R f
  let B := X.selections.support C
  have hdepq (W : Config G' n) :
      DependsOn (Ψ W) ((I ∪ X.fixed B m : Finset G) : Set G) := by
    rw [← hi,free_fixed_union]
    exact hTest.input choice hchoice W
  rcases hno with hn | hzero
  · exact test_chart_jets X (X.selections.support C) m I₀ I V η A hI hu Ψ (X.GoodOutput C) M
      hTest.nonneg
      hGood hrot (hTest.output choice) hdepq (hTest.smooth hn choice hchoice)
      (hTest.jets hn choice hchoice)
  · have hz (z : Fin j → ℝ) : z = 0 := by
      funext i
      have hh := i.isLt
      omega
    have hvalue (v : I → Amb n) : ‖f v 0‖ ≤ M := by
      unfold f stepTest
      rw [rotate_zero]
      exact hTest.value choice hchoice V hGood _
    have hconst (v : I → Amb n) : f v = fun _ => f v 0 := funext fun z => congrArg (f v) (hz z)
    constructor
    · refine ⟨M,hTest.nonneg,Filter.Eventually.of_forall fun z v => ?_⟩
      rw [hconst]
      exact ⟨contDiffAt_const,fun k hk => by
        by_cases h : k = 0
        · subst k; simpa using hvalue v
        · simp [iteratedFDeriv_const_of_ne h,hTest.nonneg]⟩
    · intro _ _ v
      apply Tools.jetAt_jetNorm_le
      rw [hconst]
      exact ⟨contDiffAt_const,fun k hk => by
        by_cases h : k = 0
        · subst k; simpa using hvalue v
        · simp [iteratedFDeriv_const_of_ne h,hTest.nonneg]⟩

end SigmaModel.WeightLaw


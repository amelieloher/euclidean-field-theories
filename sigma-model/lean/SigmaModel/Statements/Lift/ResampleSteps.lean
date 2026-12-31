module

public import SigmaModel.Statements.Lift.History

/-!
# Coupling steps for resampling

l.lift.resample, L3823–L3845. Use the explicit block density and the existing
shortest-rotation and maximal couplings. Each coupling is a kernel of both inputs,
including on inputs where a mean length test fails.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SigmaModel

/-- Output law of one block, with the lattice-indexed readout used by `StepGrid.blockKernel`. -/
noncomputable def liftBlockLaw {n : ℕ} (g : StepGrid) (b : ℝ) (q : Config g.block n) :
    Measure (Sph n) :=
  open Classical in
  (sphUnif n).withDensity fun V =>
    ENNReal.ofReal (g.blockKernel b (fun k => if hk : k ∈ g.block then (q ⟨k, hk⟩ : Amb n)
      else 0) V)

/-- The mean-branch test of L3830. -/
noncomputable def liftBlockMean {n : ℕ} (g : StepGrid) (q : Config g.block n) : Amb n :=
  open Classical in
  g.mean (fun x => if hx : x ∈ g.block then (q ⟨x, hx⟩ : Amb n) else 0)

/-- l.lift.resample, common-rotation step (L3830–L3835).
Input: `Bg.ShortestRotationCoupling` and the uniform maximum bump weight.
Equal input blocks have equal outputs, including when the length test fails. -/
def LiftResampleRotationStep.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ A : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (g : StepGrid) (b : ℝ), g.IsRegular A → 0 < b →
    ∃ κ : Kernel (Config g.block n × Config g.block n) (Sph n × Sph n),
      IsMarkovKernel κ ∧
      ∀ (q q' : Config g.block n),
        (κ (q, q')).map Prod.fst = liftBlockLaw g b q ∧
        (κ (q, q')).map Prod.snd = liftBlockLaw g b q' ∧
        (q = q' → ∀ᵐ z ∂κ (q, q'), z.1 = z.2) ∧
        ∀ δ : ℝ, 0 ≤ δ → (∀ x, ‖(q x : Amb n) - (q' x : Amb n)‖ ≤ δ) →
          Nat.card {x : g.block // q x ≠ q' x} ≤ 18 →
          3 / 4 ≤ ‖liftBlockMean g q‖ → 3 / 4 ≤ ‖liftBlockMean g q'‖ →
          ∀ᵐ z ∂κ (q, q'), ‖(z.1 : Amb n) - (z.2 : Amb n)‖ ≤ C / g.side ^ 2 * δ

/-- l.lift.resample, maximal step (L3836–L3842). Polar integration bounds the derivative
of the mean-branch density. Input: `Bg.MaximalCoupling`. The probability of
disagreement is measurable by the diagonal of the sphere product. -/
def LiftResampleMaximalStep.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ A : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ (g : StepGrid) (b : ℝ), g.IsRegular A → 1 ≤ b →
    ∃ κ : Kernel (Config g.block n × Config g.block n) (Sph n × Sph n),
      IsMarkovKernel κ ∧
      ∀ (q q' : Config g.block n),
        (κ (q, q')).map Prod.fst = liftBlockLaw g b q ∧
        (κ (q, q')).map Prod.snd = liftBlockLaw g b q' ∧
        (q = q' → ∀ᵐ z ∂κ (q, q'), z.1 = z.2) ∧
        ∀ δ : ℝ, 0 ≤ δ → (∀ x, ‖(q x : Amb n) - (q' x : Amb n)‖ ≤ δ) →
          Nat.card {x : g.block // q x ≠ q' x} ≤ 18 →
          3 / 4 ≤ ‖liftBlockMean g q‖ → 3 / 4 ≤ ‖liftBlockMean g q'‖ →
          κ (q, q') {z | z.1 ≠ z.2} ≤ ENNReal.ofReal (C * Real.sqrt b / g.side ^ 2 * δ)

end SigmaModel

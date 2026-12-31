module

public import SigmaModel.Proofs.Step.WindowRetained.GaussianWindow
public import SigmaModel.Proofs.Step.WindowRetained.GaussianPair
public import SigmaModel.Proofs.Step.WindowRetained.PaddedRegion
public import SigmaModel.Proofs.Step.WindowRetained.WindowValueLocal

/-! The complete Gaussian window gives the finite Wick identity and its
integrability witnesses simultaneously, LowWindowRetainedBound, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

/-- The marginal law input with its common region covariance entries. -/
@[expose] def RegionalWickData (n : ℕ) (X₀ : StepData) : Prop :=
  let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
  ∀ B : Finset Lattice,
    (∀ x y : Lattice, planeBall x (3*X.range+3) ⊆ X.free B ∅ →
      y ∈ X.free B ∅ → X.covK B ∅ x y = (X₀.shortIn n).ops.cov x y) ∧
    ∀ A : Finset (X.free B ∅),
      (∀ x ∈ A, planeBall x.1 (3*X.range+3) ⊆ X.free B ∅) →
      Measure.map
        (fun Z : X.free B ∅ × Fin n → ℝ => fun p : A × Fin n => Z (p.1.1,p.2))
        (X.noise n B ∅) =
      Bg.gaussianCoords 0 (Matrix.kronecker
        (Matrix.of fun x y : A => (X₀.shortIn n).ops.cov x.1.1 y.1.1)
          (1 : Matrix (Fin n) (Fin n) ℝ))

theorem uniform_wick_data (hW : LowWindowMarginals.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ _ X => RegionalWickData n X := hW n Cl hn hCl

end SigmaModel.WindowRetained

module

public import SigmaModel.Defs.Step.MovedIntegrand

/-! The zero-noise orbit (l.step.contract/short, L1842–L1864). -/

@[expose] public section


namespace SigmaModel


/-- The deterministic orbit, evaluated at the same cutoffs and zero Gaussian noise. -/
noncomputable def StepOn.orbitAtZero {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepOn 𝕜 n Lattice Lattice) (x : Lattice) (Q : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (f : Config Lattice n → 𝕜) (V : Config Lattice n) : 𝕜 :=
  ∑ γ ∈ X.sym, X.movedIntegrand x (Q.image (turnAt γ x)) (E.image (turnEdgeAt γ x))
    (fun q => f fun y => q (turnAt γ x y)) V 0

end SigmaModel

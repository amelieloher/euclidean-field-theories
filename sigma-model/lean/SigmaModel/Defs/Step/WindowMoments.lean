module

public import SigmaModel.Defs.Step.FormalEval

/-! Finite restrictions in Wick evaluation (l.step.restore/moments, L2026–L2060). -/

@[expose] public section


namespace SigmaModel


open Classical in
/-- The monomials whose legs belong to the finite window. -/
noncomputable def Gram.inWindow {X X' : Type} (F : Gram X X') (I : Finset (Leg X X')) :
    Gram X X' :=
  fun m => if ∀ s ∈ m.support, ∀ a ∈ s, a ∈ I then MvPowerSeries.coeff m F else 0

open Classical in
/-- The retained singles and the ordered pairs, including repetitions, at one order. -/
noncomputable def FormalInput.windowMoment {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (I : FormalInput X X') (J : Finset (Leg X X')) (B : Finset X') (Y : X') (j : ℕ) :
    Gram X X' :=
  -I.avgNoise ((I.term j Y).inWindow J) - (1 / 2 : ℝ) •
    ∑ Z ∈ B, ∑ p ∈ Finset.antidiagonal j,
      gramCov I.n I.ops.cov ((I.term p.1 Y).inWindow J) ((I.term p.2 Z).inWindow J)

/-- Legs in the unmarked window, with all output arguments in the gather ball. -/
noncomputable def StepOn.windowLegs {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepOn 𝕜 n Lattice Lattice) (B : Finset Lattice) : Finset (Leg Lattice Lattice) := by
  classical
  exact insert .pole ((B.image Leg.out) ∪ ((X.free B ∅).image Leg.noise))

end SigmaModel

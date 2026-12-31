module

public import SigmaModel.Defs.Step.Restore

/-! The small-support split of a restored torus family (L6999–L7028, V3). -/

@[expose] public section


namespace SigmaModel


variable {G : Type} [AddCommGroup G] {n : ℕ}

open Classical in
/-- A projected support with a small bulk representative. -/
def Periods.HasSmallLift (T : Periods G) (w : ℝ) (P : Finset G) : Prop :=
  ∃ Q : Finset Lattice, IsSmallSet w Q ∧ Q.image T.proj = P

open Classical in
/-- Restrict a torus smooth list to the specified side of the small-support split. -/
noncomputable def splitRestoredTerms (T : Periods G) (w : ℝ) (small : Bool)
    (F : TermFamily ℂ n G) : TermFamily ℂ n G :=
  fun o P E V => if (T.HasSmallLift w P ↔ small = true) then F o P E V else 0

open Classical in
/-- Restrict a torus cover list to the specified side of the small-support split. -/
noncomputable def splitRestoredCover (T : Periods G) (w : ℝ) (small : Bool)
    (F : WeightFamily ℂ n G) : WeightFamily ℂ n G :=
  fun P E V => if (T.HasSmallLift w P ↔ small = true) then F P E V else 0

/-- A common absolute bound on an open disk for a series of scalar functions. -/
def DiskMajorized {ι : Type} (U : Set ℂ) (f : ι → ℂ → ℂ) : Prop :=
  ∃ N : ι → ℝ, Summable N ∧ ∀ i z, z ∈ U → ‖f i z‖ ≤ N i

/-- Holomorphy of the tested rotation jets, through the specified order. -/
def DiskSmoothJets (T : Periods G) (u : ℝ) (r : ℕ) (U : Set ℂ)
    (F : ℂ → TermFamily ℂ n G) : Prop :=
  ∀ o P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) → ∀ j ≤ r, ∀ A : Fin j → G → Skew n,
    DifferentiableOn ℂ (fun z => iteratedFDeriv ℝ j
      (fun t => F z o P E (rotateSpins A t V)) 0 (fun i => Pi.single i 1)) U

end SigmaModel

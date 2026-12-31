module

public import SigmaModel.Statements.Drift.Run

/-!
# t.step, d.intro.obs and t.stiff, L327–353, L2141–2172 and L2635–2678

The ordinary-grid tower and the identification of its square-torus densities.
-/

@[expose] public section

namespace SigmaModel

/-- L2141–2157 and L2182–2186. The ordinary free tower and its formal steps use the same
edge roots as the geometry of Theorem B. The inputs are exists_regularTower and GeometryValid.
This assertion constructs the formal data and carries no integral. -/
def OrdinaryTower.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∃ (𝒞 : StepClass) (B : ℝ) (L₀ : ℕ),
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∃ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
        𝒯.n = n ∧ 𝒯.grid = (fun _ => ordinaryGrid φ L) ∧ 𝒯.sym = Finset.univ ∧
        𝒯.IsRegular 𝒞 κ C ε ∧ (𝒯.rules 𝒞.d 𝒞.R ε).geom.IsValid φ L B

/-- L327–332, L762–772, L2141–2151 and L2664–2666. The density supplied by HasPrefix on
a square chain is for the literal iterated observation. OrdinaryStep identifies each step,
LevelDensitySmooth supplies continuity, and with it integrability, for every `L ≥ 8`, and
rectChain_isAdmitted gives admission. -/
def SquarePrefix.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∀ (L : ℕ) [NeZero L], 8 ≤ L → ∀ K : StepRules,
    K.grid = (fun _ => ordinaryGrid φ L) → ∀ (s : StepScales n) (C β : ℝ) (b : ℕ → ℝ)
      (Y : ℕ → BulkPart ℝ n) (j : ℕ), 3 ≤ C → 0 < β → (∀ i < j, 0 < b i) → (∀ i ≤ j, 1 ≤ s.M i) →
      j ≤ s.N → K.HasPrefix s C β b Y j → ∀ (w : ℕ) [NeZero w],
        (∀ i ≤ j, C * s.M i ≤ (L : ℝ) ^ (j - i) * w) →
          K.DensityAt s j (b j) (Y j) (Periods.square w w) w
            (obsIter φ L w j b fun q => Real.exp (-torusEnergy β q))

end SigmaModel

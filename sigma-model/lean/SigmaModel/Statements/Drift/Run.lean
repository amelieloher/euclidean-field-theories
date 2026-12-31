module

public import SigmaModel.Defs.Step.FormalStep
public import SigmaModel.Statements.Drift.Scales

/-!
# t.step and t.stiff, L2141–2167 and L2638–2662

The ordinary-grid interface to the stopped induction in Section 6.
-/

@[expose] public section

namespace SigmaModel

/-- t.step and t.stiff (L2141–2167, L2638–2662). The regular formal tower supplies
the ordinary free and formal data. The prefix includes the density identities,
whose observable integrals use ObserveMass. The run gives a prefix for each admitted
length as long as every input to that prefix lies in its interval. -/
def OrdinaryRun.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass,
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    IsDyadic L →
    ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (ε : ℕ → EdgeCoef) (σ : ℕ → ℕ → ℝ) (U : ℝ),
      𝒯.n = n → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
      𝒯.IsRegular 𝒞 κ C ε → (∀ i, CoefBound (𝒯.poly i) σ U) →
      ∃ C₀ : ℝ, ∀ C_L : ℝ, C₀ ≤ C_L →
        ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D →
        ∃ H₀ E : ℝ, 1 < H₀ ∧ 0 ≤ E ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
          let N := gridTop n L H β
          let s : StepScales n := ⟨L, H, P, D, N⟩
          ∃ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n), b 0 = β ∧ (Y 0).vol = 0 ∧
            HasStoppedDrift n L N 𝒯.α 𝒯.ζ b E D H ∧
            ∀ j ≤ N, (∀ i < j, s.InRange i (b i)) →
              (𝒯.rules 𝒞.d 𝒞.R ε).HasPrefix s C_L β b Y j

end SigmaModel

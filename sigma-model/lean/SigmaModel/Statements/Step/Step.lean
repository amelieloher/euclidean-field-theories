module

public import SigmaModel.Defs.Step.FormalStep

/-!
# Regular densities along the grid (paper, L2141-L2175)

`Step` is t.step for every sequence of lawful grids with sides `L` or `5L` and every lattice of
periods. `StepErrors` lists the inequalities between the scales of two consecutive levels which its
proof uses. The proof of `Step` from `Restore`, `InitialDensity` and `StepErrors` is checked in
`Statements/Step/Assembly.lean`.
-/

@[expose] public section

namespace SigmaModel

/-- The inequalities of the proof of t.step (L2159-L2167) at a step with `k ≥ 1` observations left
and the strength `b`; `h, δ, u, p, w` are those of level `k`, a dash means level `k - 1`. -/
structure IsStepError (n L : ℕ) (H P D : ℝ) (m : ℕ) (K : ℝ) (k : ℕ) (b : ℝ) : Prop where
  /-- `δ ≤ g⁴` -/
  small : 0 ≤ stepDelta n L H D k ∧ stepDelta n L H D k ≤ (b ^ 2)⁻¹
  /-- `δ_k ≤ 2 δ_{k-1}` -/
  ratio : stepDelta n L H D k ≤ 2 * stepDelta n L H D (k - 1)
  /-- `C_L g⁶ X_*^m ≤ δ_{k-1}/2` -/
  order : K * (√b)⁻¹ ^ 6 * (1 + stepM n L H k + stepP n L H P k) ^ m ≤ stepDelta n L H D (k - 1) / 2
  /-- `C_L g^{1/4} e^{-√p} ≤ w_{k-1}` -/
  cover : K * (√b)⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-√(stepP n L H P k)) ≤ stepW n L H P (k - 1)
  /-- `(u')^{-2} δ_{k-1} ≤ 4 h δ_k` -/
  shift : 0 < stepU n L H P (k - 1) ∧
    stepDelta n L H D (k - 1) ≤
      4 * (stepH n L H k * stepDelta n L H D k) * stepU n L H P (k - 1) ^ 2
  /-- a bounded increment leaves the interval by a bounded factor only -/
  comparable : 0 < stepH n L H (k - 1) ∧ ∀ b' : ℝ,
    |b' - b| ≤ K + 4 * (stepH n L H k * stepDelta n L H D k) →
      stepH n L H (k - 1) / 3 ≤ b' ∧ b' ≤ 3 * stepH n L H (k - 1)

/-- **The errors of a step fit into the bounds of the next level** (L2150-L2167). `D_log` is
compared with `P_cut` through a number which depends on the power `m` only, not on `L`.

Proof: with `x = log H(k)` and `P ≥ 2`, `1 + M + p ≤ 4 x^P`, so the third line is
`C_L x^{Pm} ≤ (log H(k-1))^D` up to a constant factor, true for `D > Pm` and large `H`. The ratios
`H(k)/H(k-1)` and `log H(k)/log H(k-1)` tend to one, uniformly in `k`. `√p ≥ p^{1/4} ≥ (p')^{1/4}`
since `p ≥ 1`. The bounds of `LargeScales` may be used for each fixed `D`. -/
def StepErrors.Stmt : Prop :=
  ∀ n m : ℕ, 3 ≤ n → ∃ P₀ Clog : ℝ, 0 < Clog ∧ ∀ (L : ℕ) (K P D : ℝ), 2 ≤ L → 1 ≤ K → P₀ ≤ P →
    Clog * P + 2 < D → ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ (k : ℕ) (b : ℝ), 1 ≤ k →
      stepH n L H k / 2 ≤ b → b ≤ 2 * stepH n L H k → IsStepError n L H P D m K k b

/-- **Regular densities** (t.step, L2141-L2147, proof L2149-L2175) for the regular free tower and
the formal steps `𝒯`, with grids of side `L` or `5L`.

There is a common strength sequence `b` with `b 0 = β` and a common bulk sequence `Y` with
zero initial volume scalar, such that
**for every length** `j ≤ N`, as long as the strengths before level `j` are in their intervals, the
densities through level `j` are regular on every chain of tori which admits a prefix of length `j`
(`StepRules.HasPrefix`: common strengths, volume scalars and bulk data for all periods; literal
densities, so no factor is lost). Moreover
`b_{i+1} - b_i = α_i + ζ_i/b_i + O_L(H(k) δ_k)` and `b_{i+1} ≍ H(k-1)`, also at the first exit.

The order of the constants is `L`, the tower with the norms `σ, U` of its polynomials, `C_L`,
`P_cut`, `D_log`, `H`; the thresholds for `P_cut` and `D_log` do not depend on `L`. The bounds are
uniform in `H, N, β`, the level and the periods. The initial interval is `[H(N)/2, 2H(N)]`
(L2142), including for `j = 0`. Its lower half uses `InitialDensityHalf` (L1096–L1103).
Arbitrary period lattices and the pointwise density identity implement the corrected statement.

Integrability and measurability of the densities follow from the class (`ObserveMass`). -/
def Step.Stmt : Prop :=
  ∀ (n : ℕ) (𝒞 : StepClass), 3 ≤ n → ∃ (L₀ : ℕ) (P₀ Clog : ℝ), 1000 < P₀ ∧ 0 < Clog ∧
    ∀ L : ℕ, L₀ ≤ L → ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (ε : ℕ → EdgeCoef) (σ : ℕ → ℕ → ℝ) (U : ℝ),
      𝒯.n = n → 𝒯.IsRegular 𝒞 κ C ε → (∀ i, (𝒯.grid i).side = L ∨ (𝒯.grid i).side = 5 * L) →
      (∀ i, CoefBound (𝒯.poly i) σ U) →
      ∃ C₀ : ℝ, 3 ≤ C₀ ∧ ∀ C_L : ℝ, C₀ ≤ C_L → ∀ P D : ℝ, P₀ ≤ P → Clog * P + 2 < D →
        ∃ H₀ E : ℝ, 1 < H₀ ∧ 0 < E ∧ ∀ (H β : ℝ) (N : ℕ), H₀ ≤ H →
          stepH n L H N / 2 ≤ β → β ≤ 2 * stepH n L H N →
          let s : StepScales n := ⟨L, H, P, D, N⟩
          ∃ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n), b 0 = β ∧ (Y 0).vol = 0 ∧
            ∀ j ≤ N, (∀ i < j, s.InRange i (b i)) →
              (𝒯.rules 𝒞.d 𝒞.R ε).HasPrefix s C_L β b Y j ∧
              ∀ i < j, |b (i + 1) - b i - (𝒯.α i + 𝒯.ζ i / b i)| ≤ E * s.h i * s.δ i ∧
                s.h (i + 1) / 3 ≤ b (i + 1) ∧ b (i + 1) ≤ 3 * s.h (i + 1)

end SigmaModel



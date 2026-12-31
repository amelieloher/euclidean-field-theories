module

public import SigmaModel.Defs.Count.Tower
public import SigmaModel.Statements.Obs.Loads
public import SigmaModel.Statements.Obs.Scales

/-!
# The common periods (L6762–L6768, L6859–L6945)

The period comparison is made at one terminal matrix, on arbitrary finite quotients.
The bulk data of a calculation are independent of the entire chain of period lattices.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- l.count.common/indices, L6891–L6911. A long terminal lattice admits the whole prefix:
`latticeChain_isCompatible` and `Periods.IsCoarse.long_iff` give the scales, and
`LoadProjection`, `SmallSupport` and `SmallProjection` supply the support geometry.
The length threshold may depend on `H`, and is uniform in the terminal lattice and depth. -/
def CountCommonIndices.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → ∀ (hL : 2 ≤ L) φ, IsBump φ →
    ∀ C H : ℝ, 0 < C → 1 < H →
    ∃ w : ℝ, 3 ≤ w ∧ ∀ (N : ℕ), 1 ≤ N →
    ∀ (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0),
    (Periods.ofSubgroup (Bg.periodLattice D)).Long w →
    ∀ (g : CountGridKind) (P Dlog : ℝ),
      (countLatticeChain g φ L N D (zero_lt_two.trans_le hL) hD).IsAdmitted (g.grid φ L)
        (⟨L, H, P, Dlog, N⟩ : StepScales n) C N

/-- l.count.common/density, L6763–L6764 and L6859–L6927. Through the first possible exit the
output is a regular density. The inclined first step has zero old polynomials and a regular grid;
the absolute bounds use the same Exp and Step results as the ordinary run. E2 and V3 are the
support and agreement fields of `HasPrefix`. They give summability. The observation law gives
measurability. -/
def CountCommonDensity.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass,
    ∃ L₀ : ℕ, ∀ L ≥ L₀, 2 ≤ L →
    ∀ (g : CountGridKind) (T : CountTower), T.IsRegular g φ n L 𝒞 →
    ∀ (σ : ℕ → ℕ → ℝ) (U : ℝ), (∀ i, CoefBound (T.formal.poly i) σ U) →
    ∃ C P₀ Clog : ℝ, 3 ≤ C ∧
      1000 < P₀ ∧ 0 < Clog ∧
    ∀ P Dlog : ℝ, P₀ ≤ P → Clog * P + 2 < Dlog →
    ∃ H₀ E : ℝ, 1 < H₀ ∧ 0 < E ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      ∃ (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
        b 0 = β ∧ (T.rules 𝒞).HasPrefix s C β b Y 0 ∧
        ∀ i < N, (∀ j ≤ i, s.InRange j (b j)) →
          (T.rules 𝒞).HasPrefix s C β b Y (i + 1) ∧
          |b (i + 1) - b i - (T.formal.α i + T.formal.ζ i / b i)| ≤ E * s.h i * s.δ i

/-- l.count.common/strength (L6765-L6766, L6929-L6942), repaired: the constant `A` of the ordinary
trajectory comes after `D_log`, as `DriftGridComparison` and `DriftIntervalDistance` supply it. The
constant `C'` of the conclusion does not depend on it, only `H₀` does. -/
def CountCommonStrength.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ C ρ : ℝ, 0 < C → 0 < ρ → ρ < 1 →
    ∃ C' : ℝ, 0 < C' ∧ ∀ Dlog E A : ℝ, 0 ≤ Dlog → 0 ≤ E → 0 ≤ A →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∀ (N : ℕ) (b₀ b α₀ ζ₀ α ζ : ℕ → ℝ),
      let s : StepScales n := ⟨L, H, 0, Dlog, N⟩
      b 0 = b₀ 0 →
      (∀ i ≤ N, s.InRange i (b₀ i) ∧
        |b₀ i - s.h i| ≤ A * (1 + Real.log (s.h i / H))) →
      (∀ i < N, |ζ₀ i| ≤ C ∧ |α i - α₀ i| + |ζ i - ζ₀ i| ≤ C * ρ ^ i) →
      (∀ i < N, |b₀ (i + 1) - b₀ i - (α₀ i + ζ₀ i / b₀ i)| ≤ E * s.h i * s.δ i) →
      (∀ i < N, (∀ j ≤ i, s.InRange j (b j)) →
        |b (i + 1) - b i - (α i + ζ i / b i)| ≤ E * s.h i * s.δ i) →
      ∀ i ≤ N, s.InRange i (b i) ∧ |b i - b₀ i| ≤ C'

/-- The exact equality for the two inclined grids (L6944), from `CountIntrinsic` and
`CountObserveReflection` on large square tori, by induction on the level. For the level `i` a chain
of length `i` is used, so the prefixes of all lengths are needed. -/
def CountCommonMirror.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ → ∀ 𝒞 : StepClass, 𝒞.IsValid → ∀ L : ℕ, 2 ≤ L → Even L →
    ∀ (T U : CountTower), T.IsRegular .plus φ n L 𝒞 → U.IsRegular .minus φ n L 𝒞 →
    ∀ (σ : ℕ → ℕ → ℝ) (C₀ : ℝ),
      (∀ i, CoefBound (T.formal.poly i) σ C₀ ∧ CoefBound (U.formal.poly i) σ C₀) →
    ∀ (s : StepScales n) (C β : ℝ) (b b' : ℕ → ℝ) (Y Y' : ℕ → BulkPart ℝ n),
      s.L = L → 1 < s.H → b 0 = β → b' 0 = β →
      (∀ i ≤ s.N, s.InRange i (b i) ∧ s.InRange i (b' i)) →
      (∀ j ≤ s.N, (T.rules 𝒞).HasPrefix s C β b Y j ∧ (U.rules 𝒞).HasPrefix s C β b' Y' j) →
      ∀ i ≤ s.N, b i = b' i ∧ (Y i).vol = (Y' i).vol

/-- l.count.common (L6762-L6768, L6770-L6945), repaired: `HasPrefix` for every length `j ≤ N`, and
the differences in the norms of Section 4. -/
def CountCommon.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ φ, IsBump φ →
    ∃ (𝒞 : StepClass) (L₀ : ℕ), 𝒞.IsValid ∧ ∀ L ≥ L₀, 2 ≤ L → IsDyadic L →
    ∃ (T : CountGridKind → CountTower) (σ : ℕ → ℕ → ℝ) (a C ρ P₀ Clog : ℝ),
      0 < a ∧ 3 ≤ C ∧
      0 < ρ ∧ ρ < 1 ∧ 1000 < P₀ ∧ 0 < Clog ∧
      (∀ g, (T g).IsRegular g φ n L 𝒞 ∧ ∀ i, CoefBound ((T g).formal.poly i) σ C) ∧
      (∀ g h i, 0 < i → (T g).DiffLe (T h) (ordinaryGrid φ L) i a (C * ρ ^ i) ∧
        CoefBound ((T g).formal.poly i - (T h).formal.poly i) σ (C * ρ ^ i)) ∧
    ∀ P Dlog : ℝ, P₀ ≤ P → Clog * P + 2 < Dlog →
    ∃ H₀ : ℝ, 1 < H₀ ∧ ∀ H β : ℝ, H₀ ≤ H → H ≤ β →
      let N := gridTop n L H β
      let s : StepScales n := ⟨L, H, P, Dlog, N⟩
      ∃ (b : CountGridKind → ℕ → ℝ) (Y : CountGridKind → ℕ → BulkPart ℝ n),
        (∀ g, b g 0 = β ∧ ∀ j ≤ N, ((T g).rules 𝒞).HasPrefix s C β (b g) (Y g) j) ∧
        ∀ i ≤ N, (∀ g, s.InRange i (b g i)) ∧
          b .plus i = b .minus i ∧ (Y .plus i).vol = (Y .minus i).vol ∧
          (∀ g, |b g i - b .ordinary i| ≤ C)

end SigmaModel

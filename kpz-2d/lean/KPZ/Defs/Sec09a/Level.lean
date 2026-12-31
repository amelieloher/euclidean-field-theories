module

public import KPZ.Defs.Sec09a.Crossing
public import KPZ.Statements.Window
public import Mathlib.Data.Int.Log

/-!
# Levels: Definition 9.12

An `ε`-level consists of parameters, integers `N, s, a ≥ 4` and reals `b ≥ 1`, `ℓ ≥ 1/ε` with four
clauses. With `s̄ = ⌊s e^{0.9ℓ}⌋` and the integers `i₁, i₂` with `4^{i₁} ≤ sb/256 < 4^{i₁+1}` and
`4^{i₂} ≤ s̄b < 4^{i₂+1}`:

1. `Â(s) ≥ b`, `Â(a) ≤ b/16`, and `Â(j) < 256b` for all integers `4 ≤ j < se^ℓ`;
2. `16a ≤ s`, `log(s/a) ≤ 0.55ℓ + 4` and `ℓ + log N ≤ εb`;
3. `s̄ ≤ min(ε, 1/16) N`, `s̄ Â*(N) ≤ εbN` and `s̄ log(2 + NA(N)/(sb)) ≤ εN`;
4. the informations (9.9) satisfy `I⁻ + I⁺ ≤ εℓ`.

`IsLevelBase` is clauses (1)–(3), which is all that (9.10) and the displacement bounds after it
use (Section 9.3: "These displacement bounds use only the first three clauses"), and
also all that Lemma 9.14 uses. `IsLevel` adds clause (4).

The paper's "parameters in `𝔖(u⋆)`" reads as `(d, v) ∈ 𝔉_±(Cw)` on the plane; the level
also fixes the probability space and the (regular) white noise `ξ` (all quantities in the
clauses depend only on the law of `ξ`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ

/-- `s̄ = ⌊s e^{0.9ℓ}⌋`, the length of the two neighbours of a level.

Definition 9.12. -/
def levelSbar (s : ℕ) (ℓ : ℝ) : ℕ :=
  ⌊(s : ℝ) * Real.exp (0.9 * ℓ)⌋₊

/-- The fine mesh `i₁` of a level: the integer with `4^{i₁} ≤ sb/256 < 4^{i₁+1}`.

Definition 9.12. `Int.log 4 r` is that integer for every `r > 0`. -/
def levelMeshFine (s : ℕ) (b : ℝ) : ℤ :=
  Int.log 4 ((s : ℝ) * b / 256)

/-- The coarse mesh `i₂` of a level: the integer with `4^{i₂} ≤ s̄b < 4^{i₂+1}`.

Definition 9.12. -/
def levelMeshCoarse (s : ℕ) (b ℓ : ℝ) : ℤ :=
  Int.log 4 ((levelSbar s ℓ : ℝ) * b)

/-- The number `n = ⌊e^{0.89ℓ}⌋` of attempts in Lemma 9.15. -/
def levelAttempts (ℓ : ℝ) : ℕ :=
  ⌊Real.exp (0.89 * ℓ)⌋₊

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Clauses (1)–(3) of an `ε`-level (Definition 9.12), with `ε ∈ (0, 1]`, parameters
`(d, v) ∈ 𝔉_±(Cw)`, integers `N, s, a ≥ 4` and reals `b ≥ 1`, `ℓ ≥ 1/ε`.

Definition 9.12. `Â = hatGrowthSize`, `Â* = hatGrowthSizeMax`,
`A = twoEndedGrowthSize`. -/
def IsLevelBase (η : Mollifier) (Cw ε : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ TwoSidedWindow Cw d v ∧ 4 ≤ N ∧ 4 ≤ s ∧ 4 ≤ a ∧ 1 ≤ b ∧ 1 / ε ≤ ℓ ∧
  -- clause (1)
  b ≤ hatGrowthSize η d v P ξ s ∧ hatGrowthSize η d v P ξ a ≤ b / 16 ∧
  (∀ j : ℕ, 4 ≤ j → (j : ℝ) < s * Real.exp ℓ → hatGrowthSize η d v P ξ j < 256 * b) ∧
  -- clause (2)
  16 * a ≤ s ∧ Real.log ((s : ℝ) / a) ≤ 0.55 * ℓ + 4 ∧ ℓ + Real.log N ≤ ε * b ∧
  -- clause (3)
  (levelSbar s ℓ : ℝ) ≤ min ε (1 / 16) * N ∧
  (levelSbar s ℓ : ℝ) * hatGrowthSizeMax η d v P ξ N ≤ ε * b * N ∧
  (levelSbar s ℓ : ℝ) * Real.log (2 + N * twoEndedGrowthSize η d v P ξ N / (s * b)) ≤ ε * N

/-- An `ε`-level (Definition 9.12): clauses (1)–(3) and clause (4),
`I⁻ + I⁺ ≤ εℓ` for the informations (9.9) with `k` uniform on the integers of `[N/3, N/2]`,
`s̄ = levelSbar s ℓ`, `i₁ = levelMeshFine s b`, `i₂ = levelMeshCoarse s b ℓ`.

Definition 9.12, Section 9.3. -/
def IsLevel (η : Mollifier) (Cw ε : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (d v : ℝ) (N s a : ℕ) (b ℓ : ℝ) : Prop :=
  IsLevelBase η Cw ε P ξ d v N s a b ℓ ∧
  neighbourInfoPast η d v P ξ N (levelSbar s ℓ) (levelMeshFine s b) (levelMeshCoarse s b ℓ) +
      neighbourInfoFuture η d v P ξ N s (levelSbar s ℓ) (levelMeshFine s b)
        (levelMeshCoarse s b ℓ) ≤
    ENNReal.ofReal (ε * ℓ)

end KPZ

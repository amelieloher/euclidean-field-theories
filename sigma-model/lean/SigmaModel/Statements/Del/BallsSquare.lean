module

public import SigmaModel.Statements.Del.Balls

/-!
# l.del.balls for a square of any side, P2:L3915–3944

`DelProductBalls` and `DelMicroscopicBalls` have this lemma for the squares of odd side about a site. The two
statements below are for every square `P`, of any side and in any position, as printed. The estimate on a fibre
(`DelSliceBalls`) is a step of the proof and is not restated. In this part of the paper `n = 3` (P2:L3731).
-/

@[expose] public section

namespace SigmaModel

open Compact Grad Del Hist MeasureTheory
open scoped ENNReal ContDiff

/-- **Lemma l.del.balls** (Comparison by product balls), P2:L3915–3922: "Let a positive measure on pairs agreeing off a
fixed square `P` have both marginals dominated by `μ_i^c`. Suppose each pair admits a path in `P` of bounded length and
excess `≤ 4ε`, `ε > 0`, with boundedly many jumps `q ↔ T_p q` at the prescribed faces. Require uniform strict margins
for `I_p` at `q` and for all cutoffs touching `P` to equal one throughout. If `H_i(q) ≤ M - 4π + 5ε` at each jump, the
integrated squared difference of `f_i` is bounded by
`C e^{7εb} (∫ ∑_{x∈P} |D_x f_i|² dμ_i^c + e^{-4πb} 𝒥_i(P))` uniformly in `H,β,i,R`, with `C` depending on the fixed
data."

* `P` is the square of side `side` with lower left corner `corner`. The constant `B` depends on the side, not on the
  position. For the squares about a site this is `DelProductBalls`.
* The law `compactLaw t b U` stands for `μ_i^c`, for every `b ≥ 1` and every energy `U` with the bounds `C`, `rate`. So
  `B` is uniform in the level, `β`, `H` and `R`.
* `BallPath` is the path of the lemma: at most `N` pieces, each an arc or a jump at one of the faces, total length
  at most `length`, `H_i ≤ M + 4ε` throughout, margins `δ`, and `H_i ≤ M - 4π + 5ε` at the uninserted side of each
  jump. Its existence is asked for almost every pair. No measurable choice of the path and no measurable set of pairs
  is assumed.
* `faces` are the prescribed faces, and their test squares lie in `P`. The last term is `𝒥_i(P)`. Without jumps one
  takes no faces, and this term is zero.
* `100000 (D s + 1) < R` is the lower bound on the sides, P2:L3960. -/
def DelSquareBalls.Stmt : Prop :=
  ∀ t : Tests, t.Valid → ∀ (C rate : ℝ), 0 < C → 0 < rate →
    ∀ ψ, InsertionCutoff ψ → ∀ (D s : ℝ), 1 ≤ D → 1 ≤ s →
    ∀ frame, Del.IsFrame frame →
    ∀ (eps δ length : ℝ) (N side : ℕ), 0 < eps → 0 < δ → 0 ≤ length →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    100000*(D*s+1) < R →
    ∀ (b : ℝ) (U : Spins R 3 → ℝ), 1 ≤ b →
      IsRegularEnergy t.τ C rate U →
      0 < compactZ t b U → IsProbabilityMeasure (compactLaw t b U) →
    ∀ (corner : Site R R) (faces : Finset (Site R R)),
      let μ := compactLaw t b U
      let P := square corner side
      (∀ p ∈ faces, testSquare D s p ⊆ P) →
    ∀ (pair : Measure (Spins R 3 × Spins R 3)),
      pair.map Prod.fst ≤ μ → pair.map Prod.snd ≤ μ →
      (∀ᵐ z ∂pair, BallPath t P faces U ψ D s frame eps δ length N z.1 z.2) →
      ∀ f : Spins R 3 → ℂ, Measurable f → boundedTest f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart (chart t.τ)) →
        pairCost f pair ≤ ENNReal.ofReal (B*Real.exp (7*eps*b)) *
          ((∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂μ) +
            ENNReal.ofReal (Real.exp (-4*Real.pi*b)) *
              insertionCostOn ψ D s frame (baseSite D s) μ f faces)

/-- **Lemma l.del.balls**, last sentence, P2:L3921: "Without jumps the gradient bound holds also microscopically." By
P2:L3912 this means the same bound for `f, μ_R, β, 𝒱/β` on the full product without cutoffs.

`P` is the square of side `side` with lower left corner `corner`, and the constant depends on the side, not on the
position. The path of the pair is a `JoinPath`: it changes only the spins in `P`, has length at most `length`, and its
energy is at most `M + 4ε`. It is asked for almost every pair, without a measurable choice. For the squares about a site
this is `DelMicroscopicBalls`. -/
def DelSquareMicroscopicBalls.Stmt : Prop :=
  ∀ (eps length : ℝ) (side : ℕ), 0 < eps → 0 ≤ length →
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ β : ℝ, 1 ≤ β → ∀ corner : Site R R,
    ∀ (pair : Measure (Spins R 3 × Spins R 3)),
      let μ := torusLaw β R R 3
      let P := square corner side
      pair.map Prod.fst ≤ μ → pair.map Prod.snd ≤ μ →
      (∀ᵐ z ∂pair, JoinPath Finset.univ P z.1 z.2 length
        (max (torusEnergy 1 z.1) (torusEnergy 1 z.2) + 4*eps)) →
      ∀ f : Spins R 3 → ℂ, Measurable f →
        ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        pairCost f pair ≤ ENNReal.ofReal (B*Real.exp (7*eps*β)) *
          ∫⁻ q, ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) ∂μ

end SigmaModel
